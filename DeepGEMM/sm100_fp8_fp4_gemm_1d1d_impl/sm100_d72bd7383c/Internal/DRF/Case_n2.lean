import DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.Internal.DRF.Summary
import Reconstruct.DlfDrf.PipeDrf2D

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 64000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.PipeDrf2D
open _ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj4096ELj4096ELj128ELj256ELj128ELj4ELj128ELj128ELj128ELj3ELj2ELj128ELj128ELj1ELb0ELj148ELb0ELb0ELNS_8GemmTypeE4ELb1EN7cutlass12float_e4m3_tES6_fNS_8epilogue9operators8IdentityEEEvPijjjT28_14CUtensorMap_stSC_SC_SC_SC_

namespace DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.DRF

def tmapValsDrf_n2 : List (Nat × ℤ) := ([(320, 512), (448, 1024), (64, 16384), (192, 32768)] : List (Nat × Nat)).map (fun x => (x.1, Int.ofNat x.2))

private def pt0 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)
private def pt1 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.rem)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt0) (SymTerm.const 3)
private def pt2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3)
private def pt4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt3) (SymTerm.const 0))
private def pt5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt6 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt5) (SymTerm.const 10) (SymTerm.const 0)
private def pt7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt8 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)
private def pt9 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt8) (SymTerm.const 3))
private def pt10 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt8) (SymTerm.const 3)
private def pt11 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt10)
private def pt12 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt11) (SymTerm.const 11) (SymTerm.const 0)
private def pt13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt10)
private def pt14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt6) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt7) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt12) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt13) (SymTerm.const 10) (SymTerm.const 0)))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt14) (SymTerm.const 2)) (SymTerm.const 0)
private def pt16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt3) (SymTerm.const 1))
private def pt17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt3) (SymTerm.const 2))
private def pt18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.div)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.rem)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt0) (SymTerm.const 6)) (SymTerm.const 3)) (SymTerm.const 1)
private def pt19 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt13) (SymTerm.const 11) (SymTerm.const 0)
private def pt20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt6) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt7) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt11) (SymTerm.const 10) (SymTerm.const 0)) (pt19))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt21 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt20) (SymTerm.const 2)) (SymTerm.const 0)
private def pt22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt5) (SymTerm.const 9) (SymTerm.const 0)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt7) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt12) (pt19))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt22) (SymTerm.const 2)) (SymTerm.const 0)
private def pt24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3))
private def pt25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt3)
private def pt26 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt25) (SymTerm.const 11) (SymTerm.const 0)
private def pt27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt3)
private def pt28 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt27) (SymTerm.const 11) (SymTerm.const 0)
private def pt29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt26) (pt28))
private def pt30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 288230376151711744) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt26) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt27) (SymTerm.const 10) (SymTerm.const 0)))
private def pt32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt24) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt25) (SymTerm.const 10) (SymTerm.const 0)) (pt28))
private def pt33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)
private def pt34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (pt33) (SymTerm.const 3)) (SymTerm.const 8)
private def pt35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt34) (SymTerm.const 184920)
private def pt36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt35) (SymTerm.const 184920)
private def pt37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 4)
private def pt38 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt37) (SymTerm.const 0))
private def pt39 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt7) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt8) (SymTerm.const 2)) (SymTerm.const 0)
private def pt40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt39) (SymTerm.const 1)
private def pt41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt37) (SymTerm.const 2))
private def pt42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt40) (SymTerm.const 2)
private def pt43 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt38) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt40) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt39) (SymTerm.const 2))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt41) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt40) (pt42)) (SymTerm.const 0))
private def pt44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app1 (PtxSem.Symbolic.Fn1.iun   (PtxSem.Semantics.IUn.not)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt33) (SymTerm.const 1))) (SymTerm.const 1)
private def pt45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt35) (SymTerm.const 184928)
private def pt46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt37) (SymTerm.const 1))
private def pt47 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 2) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.const 0)
private def pt48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt47) (SymTerm.const 1)
private def pt49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt37) (SymTerm.const 3))
private def pt50 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt46) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt48) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt47) (SymTerm.const 2))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt48) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt48) (SymTerm.const 2))) (SymTerm.const 0))
private def pt51 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (pt29) (SymTerm.const 0)
private def pt52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt51) (SymTerm.const 1)
private def pt53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt52) (SymTerm.const 2)) (SymTerm.const 0)
private def pt54 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (pt31) (SymTerm.const 0)
private def pt55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt54) (SymTerm.const 1)
private def pt56 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt55) (SymTerm.const 2)) (SymTerm.const 0)
private def pt57 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (pt32) (SymTerm.const 0)
private def pt58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt57) (SymTerm.const 1)
private def pt59 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt58) (SymTerm.const 2)) (SymTerm.const 0)
private def pt60 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 96) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))) (SymTerm.const 0)
private def pt61 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 0)) (SymTerm.const 4294967295) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 1))
private def pt62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (pt61) (SymTerm.const 3)) (SymTerm.const 8)) (SymTerm.const 184936)
private def pt63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt42) (SymTerm.const 0)
private def pt64 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt38) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt40) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt63) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt41) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt40) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt63) (SymTerm.const 0) (SymTerm.const 1))) (SymTerm.const 0))
private def pt65 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt61) (SymTerm.const 1)) (SymTerm.const 1)
private def pt66 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)
private def pt67 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (pt66) (SymTerm.const 0)
private def pt68 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt67) (SymTerm.const 1)
private def pt69 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt68) (SymTerm.const 2)
private def pt70 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt69) (SymTerm.const 0)
private def pt71 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt46) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt68) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt70) (SymTerm.const 0) (SymTerm.const 1))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt68) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt70) (SymTerm.const 1) (SymTerm.const 0))) (SymTerm.const 0))
private def pt72 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt34) (SymTerm.const 184904)
private def pt73 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)
private def pt74 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt66) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt73)) (SymTerm.const 1) (SymTerm.const 0))
private def pt75 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (pt74) (SymTerm.const 0)
private def pt76 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 24) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt77 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.const 4294967295) (pt33)) (SymTerm.const 1)
private def pt78 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (pt77) (SymTerm.const 3)) (SymTerm.const 8)) (SymTerm.const 184904)
private def pt79 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt78) (SymTerm.const 184904)
private def pt80 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (pt75) (SymTerm.const 1)
private def pt81 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt38) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt80) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt80) (SymTerm.const 2))) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt41) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt80) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt75) (SymTerm.const 2))) (SymTerm.const 0))
private def pt82 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt77) (SymTerm.const 1)) (SymTerm.const 1)
private def pt83 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt78) (SymTerm.const 184912)
private def pt84 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt46) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt68) (pt69)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt68) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt67) (SymTerm.const 2))) (SymTerm.const 0))
private def pt85 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 16) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt86 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt78) (SymTerm.const 32)
private def pt87 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt86) (SymTerm.const 184944)
private def pt88 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt86) (SymTerm.const 184936)
private def pt89 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 1) (SymTerm.const 0)
private def pt90 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (pt89)
private def pt91 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 8) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt92 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 2) (SymTerm.const 0)
private def pt93 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (pt92)
private def pt94 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 3) (SymTerm.const 0)
private def pt95 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (pt94)
private def pt96 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 4) (SymTerm.const 0)
private def pt97 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (pt96)
private def pt98 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 5) (SymTerm.const 0)
private def pt99 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (pt98)
private def pt100 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 6) (SymTerm.const 0)
private def pt101 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (pt100)
private def pt102 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 7) (SymTerm.const 0)
private def pt103 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (pt102)
private def pt104 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 8) (SymTerm.const 0))
private def pt105 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 9) (SymTerm.const 0))
private def pt106 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 10) (SymTerm.const 0))
private def pt107 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 11) (SymTerm.const 0))
private def pt108 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 12) (SymTerm.const 0))
private def pt109 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 13) (SymTerm.const 0))
private def pt110 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 14) (SymTerm.const 0))
private def pt111 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (pt78) (SymTerm.const 16)
private def pt112 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt111) (SymTerm.const 184920)
private def pt113 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt111) (SymTerm.const 184928)
private def pt114 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt85) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt2) (SymTerm.const 15) (SymTerm.const 0))

private def tids_0 : List Nat := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
 94, 95]
private def tids_1 : List Nat := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151,
 152, 153, 154, 155, 156, 157, 158, 159]
private def tids_2 : List Nat := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183,
 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231,
 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]

private def cd_n2_0 : List SymDagNode := [
  .var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX)),
  .var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32)),
  .const 127,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 1 2,
  .const 7,
  .app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 3 4,
  .const 6,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 5 6,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ge)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 0 7,
  .app1 (PtxSem.Symbolic.Fn1.pnot) 8,
  .var (PtxSem.Symbolic.Var.tid),
  .const 5,
  .app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 10 11,
  .const 2,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 12 13,
  .app1 (PtxSem.Symbolic.Fn1.pnot) 14,
  .const 1,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 12 16,
  .app1 (PtxSem.Symbolic.Fn1.pnot) 17,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 15 18,
  .const 0,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 12 20,
  .app1 (PtxSem.Symbolic.Fn1.pnot) 21,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 19 22,
  .const 31,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 10 24,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 25 20,
  .app3 (PtxSem.Symbolic.Fn3.selp) 26 16 20,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 27 20,
  .app1 (PtxSem.Symbolic.Fn1.pnot) 28,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 23 29,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 9 30,
  .var (PtxSem.Symbolic.Var.iter 0),
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 32 13,
  .const 3,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 33 34,
  .var (PtxSem.Symbolic.Var.iter 1),
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 36 34,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 35 37,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 38 34,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 39 34,
  .const 184856,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 40 41,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 42 41,
  .const 9,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 39 44,
  .const 180224,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 45 46,
  .const 8,
  .const 184864,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 42 49,
  .const 184872,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 42 51,
  .const 10,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 39 53,
  .const 181760,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 54 55,
  .const 184832,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 40 57,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 58 57,
  .const 14,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 39 60,
  .const 32768,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 61 62,
  .const 184840,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 58 64,
  .const 184848,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 58 66,
  .const 15,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 39 68,
  .const 81920,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 69 70,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 39 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 39 16,
  .app3 (PtxSem.Symbolic.Fn3.selp) 72 20 73,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 74 34,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 75 57,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 76 57,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 74 60,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 78 62,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 76 64,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 76 66,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 74 68,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 82 70,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 74 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 74 16,
  .app3 (PtxSem.Symbolic.Fn3.selp) 84 20 85,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 86 34,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 87 57,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 88 57,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 86 60,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 90 62,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 88 64,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 88 66,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 86 68,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 94 70,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 16,
  .app3 (PtxSem.Symbolic.Fn3.selp) 96 20 97,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 98 34,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 99 57,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 100 57,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 98 60,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 102 62,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 100 64,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 100 66,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 98 68,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 106 70,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 15 17,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 108 29,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 9 109,
  .const 4,
  .app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 47 111,
  .const 16352,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 112 113,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 114,
  .const 70403103916032,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.or)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) 115 116,
  .app1 (PtxSem.Symbolic.Fn1.lo (PtxSem.Semantics.PackTy.b64)) 117,
  .const 16383,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 118 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 120 111,
  .const 4294967168,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 121 122,
  .app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 56 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 124 113,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 125,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.or)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) 126 116,
  .app1 (PtxSem.Symbolic.Fn1.lo (PtxSem.Semantics.PackTy.b64)) 127,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 128 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 129 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 130 122,
  .const 182272,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 54 132,
  .app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 133 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 134 119,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 135,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.or)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w64 }) 136 116,
  .app1 (PtxSem.Symbolic.Fn1.lo (PtxSem.Semantics.PackTy.b64)) 137,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 138 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 139 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 140 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 39 24,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 142 34,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 142 53,
  .const 2048,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 144 145,
  .app3 (PtxSem.Symbolic.Fn3.selp) 143 146 20,
  .const 4294967295,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 147 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 149 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 150 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 151 122,
  .const 11,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 142 153,
  .const 5120,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 154 155,
  .app3 (PtxSem.Symbolic.Fn3.selp) 143 156 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 157 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 158 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 159 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 160 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 147 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 162 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 163 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 164 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 165 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 157 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 167 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 168 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 169 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 170 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 147 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 172 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 173 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 174 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 175 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 157 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 177 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 178 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 179 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 180 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 147 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 182 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 183 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 184 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 185 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 157 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 187 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 188 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 189 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 190 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 74 24,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 192 34,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 192 53,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 194 145,
  .app3 (PtxSem.Symbolic.Fn3.selp) 193 195 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 196 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 197 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 198 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 199 122,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 192 153,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 201 155,
  .app3 (PtxSem.Symbolic.Fn3.selp) 193 202 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 203 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 204 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 205 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 206 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 196 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 208 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 209 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 210 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 211 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 203 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 213 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 214 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 215 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 216 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 196 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 218 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 219 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 220 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 221 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 203 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 223 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 224 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 225 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 226 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 196 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 228 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 229 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 230 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 231 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 203 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 233 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 234 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 235 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 236 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 86 24,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 238 34,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 238 53,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 240 145,
  .app3 (PtxSem.Symbolic.Fn3.selp) 239 241 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 242 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 243 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 244 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 245 122,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 238 153,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 247 155,
  .app3 (PtxSem.Symbolic.Fn3.selp) 239 248 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 249 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 250 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 251 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 252 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 242 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 254 148
]
private def cd_n2_1 : List SymDagNode := [
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 255 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 256 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 257 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 249 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 259 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 260 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 261 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 262 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 242 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 264 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 265 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 266 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 267 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 249 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 269 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 270 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 271 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 272 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 242 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 274 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 275 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 276 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 277 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 249 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 279 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 280 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 281 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 282 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 98 24,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.lt)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 284 34,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 284 53,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 286 145,
  .app3 (PtxSem.Symbolic.Fn3.selp) 285 287 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 288 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 289 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 290 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 291 122,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 284 153,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 293 155,
  .app3 (PtxSem.Symbolic.Fn3.selp) 285 294 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 295 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 296 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 297 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 298 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 288 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 300 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 301 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 302 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 303 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 295 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 305 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 306 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 307 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 308 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 288 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 310 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 311 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 312 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 313 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 295 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 315 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 316 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 317 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 318 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 288 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 320 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 321 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 322 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 323 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 295 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 325 148,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 326 119,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 327 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 328 122,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 36 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 330 13,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 331 20,
  .app1 (PtxSem.Symbolic.Fn1.pnot) 332,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 36 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 334 34,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 35 335,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 336 34,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 337 44,
  .const 32,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.rem)
  { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 10 339,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 340 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 338 341,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 342 46,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 343,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 344,
  .const 16,
  .const 180352,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 342 347,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 348,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 349,
  .const 180480,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 342 351,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 352,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 353,
  .const 180608,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 342 355,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 356,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 357,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 340 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 359 46,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 360 338,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 361,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 362,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 337 53,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 364 55,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 365 341,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 366,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 367,
  .const 128,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 366 369,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 370,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 371,
  .const 256,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 366 373,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 374,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 375,
  .const 384,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 366 377,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 378,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 379,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 341 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 365 381,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 382,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 383,
  .const 512,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 366 385,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 386,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 387,
  .const 640,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 366 389,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 390,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 391,
  .const 768,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 366 393,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 394,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 395,
  .const 896,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 366 397,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 398,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 399,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 382 385,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 401,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 402,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 19 21,
  .const 4294967292,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 12 405,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 406 111,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 404 407,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 12 405,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.ne)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 409 20,
  .app1 (PtxSem.Symbolic.Fn1.pnot) 410,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 408 411,
  .const 184952,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 9 412,
  .const 12,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 409 415,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 340 4,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 416 417,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.mulLo)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 32 16,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 148 419,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 420 16,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 421 16,
  .app2 (PtxSem.Symbolic.Fn2.setp
  (PtxSem.Semantics.Cmp.eq)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 422 20,
  .app3 (PtxSem.Symbolic.Fn3.selp) 423 4 20,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.and)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 340 4,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 424 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 426 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 427,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 428,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 429,
  .app3 (PtxSem.Symbolic.Fn3.selp) 423 6 16,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 431 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 432 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 433,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 434,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 435,
  .app3 (PtxSem.Symbolic.Fn3.selp) 423 11 13,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 437 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 438 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 439,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 440,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 441,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.sub)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 422,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 443 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 444 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 445,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 446,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 447,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 422 34,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 449 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 450 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 451,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 452,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 453,
  .app3 (PtxSem.Symbolic.Fn3.selp) 423 13 11,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 455 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 456 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 457,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 458,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 459,
  .app3 (PtxSem.Symbolic.Fn3.selp) 423 16 6,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 461 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 462 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 463,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 464,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 465,
  .app3 (PtxSem.Symbolic.Fn3.selp) 423 20 4,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.xor)
  { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 467 425,
  .app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 468 111,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 418 469,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 470,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 471,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 9 29,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 473 412,
  .const 16384,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 428 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 476,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 477,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 434 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 479,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 480,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 440 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 482,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 483,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 446 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 485,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 486,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 452 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 488,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 489,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 458 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 491,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 492,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 464 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 494,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 495,
  .app2 (PtxSem.Symbolic.Fn2.ibin
  (PtxSem.Semantics.IBin.add)
  { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 470 475,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w32)
  false
  (PtxSem.Semantics.Width.w64)
  (PtxSem.Semantics.Width.w64)) 497,
  .app1 (PtxSem.Symbolic.Fn1.cvt
  false
  (PtxSem.Semantics.Width.w64)
  false
  (PtxSem.Semantics.Width.w32)
  (PtxSem.Semantics.Width.w32)) 498,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 408 410,
  .app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) 9 500
]
private def anc_n2_0 : List Anchor2D := [
  ⟨0, 1, 0, some 0, 0, 0, 3, 0, 2, true, false, none, 924400, ⟨4, 0, 0, (-1)⟩, [3, 0, 0]⟩,
  ⟨0, 1, 0, some 1, 0, 0, 3, 1, 2, true, false, none, 924440, ⟨4, 0, 0, 0⟩, [3, 0, 0]⟩,
  ⟨0, 1, 0, some 2, 0, 0, 3, 2, 1, true, false, none, 924480, ⟨4, 0, 0, 1⟩, [3, 0, 0]⟩,
  ⟨0, 1, 0, some 3, 1, 0, 3, 0, 2, false, true, none, 924280, ⟨4, 0, 0, 0⟩, [3, 0, 1]⟩,
  ⟨0, 1, 0, some 4, 1, 0, 3, 1, 2, false, true, none, 924320, ⟨4, 0, 0, 1⟩, [3, 0, 1]⟩,
  ⟨0, 1, 0, some 5, 1, 0, 3, 2, 1, false, true, none, 924360, ⟨4, 0, 0, 2⟩, [3, 0, 1]⟩,
  ⟨0, 1, 0, some 6, 1, 0, 3, 0, 2, false, true, none, 924280, ⟨4, 0, 0, 0⟩, [3, 0, 2]⟩,
  ⟨0, 1, 0, some 7, 1, 0, 3, 1, 2, false, true, none, 924320, ⟨4, 0, 0, 1⟩, [3, 0, 2]⟩,
  ⟨0, 1, 0, some 8, 1, 0, 3, 2, 1, false, true, none, 924360, ⟨4, 0, 0, 2⟩, [3, 0, 2]⟩,
  ⟨0, 1, 0, some 9, 0, 0, 3, 0, 2, false, false, none, 924280, ⟨4, 0, 0, 0⟩, [3, 0, 3]⟩,
  ⟨0, 1, 0, some 10, 0, 0, 3, 1, 2, false, false, none, 924320, ⟨4, 0, 0, 1⟩, [3, 0, 3]⟩,
  ⟨0, 1, 0, some 11, 0, 0, 3, 2, 1, false, false, none, 924360, ⟨4, 0, 0, 2⟩, [3, 0, 3]⟩,
  ⟨0, 1, 0, some 12, 1, 0, 3, 0, 2, false, true, none, 924160, ⟨4, 0, 0, 0⟩, [3, 0, 4]⟩,
  ⟨0, 1, 0, some 13, 1, 0, 3, 1, 2, false, true, none, 924200, ⟨4, 0, 0, 1⟩, [3, 0, 4]⟩,
  ⟨0, 1, 0, some 14, 1, 0, 3, 2, 1, false, true, none, 924240, ⟨4, 0, 0, 2⟩, [3, 0, 4]⟩,
  ⟨0, 1, 0, some 15, 1, 0, 3, 0, 2, false, true, none, 924160, ⟨4, 0, 0, 0⟩, [3, 0, 5]⟩,
  ⟨0, 1, 0, some 16, 1, 0, 3, 1, 2, false, true, none, 924200, ⟨4, 0, 0, 1⟩, [3, 0, 5]⟩,
  ⟨0, 1, 0, some 17, 1, 0, 3, 2, 1, false, true, none, 924240, ⟨4, 0, 0, 2⟩, [3, 0, 5]⟩,
  ⟨0, 1, 0, some 21, 0, 0, 3, 2, 1, true, false, none, 924400, ⟨4, 0, 0, 2⟩, [3, 0, 7]⟩,
  ⟨0, 1, 0, some 22, 0, 0, 3, 0, 2, true, false, none, 924440, ⟨4, 0, 0, (-1)⟩, [3, 0, 7]⟩,
  ⟨0, 1, 0, some 23, 0, 0, 3, 1, 2, true, false, none, 924480, ⟨4, 0, 0, 0⟩, [3, 0, 7]⟩,
  ⟨0, 1, 0, some 26, 0, 0, 3, 1, 2, false, false, none, 924360, ⟨4, 0, 0, 1⟩, [3, 0, 8]⟩,
  ⟨0, 1, 0, some 27, 1, 0, 3, 2, 1, false, true, none, 924160, ⟨4, 0, 0, 3⟩, [3, 0, 9]⟩,
  ⟨0, 1, 0, some 28, 1, 0, 3, 0, 2, false, true, none, 924200, ⟨4, 0, 0, 0⟩, [3, 0, 9]⟩,
  ⟨0, 1, 0, some 29, 1, 0, 3, 1, 2, false, true, none, 924240, ⟨4, 0, 0, 1⟩, [3, 0, 9]⟩,
  ⟨0, 1, 0, some 30, 1, 0, 3, 2, 1, false, true, none, 924160, ⟨4, 0, 0, 3⟩, [3, 0, 10]⟩,
  ⟨0, 1, 0, some 31, 1, 0, 3, 0, 2, false, true, none, 924200, ⟨4, 0, 0, 0⟩, [3, 0, 10]⟩,
  ⟨0, 1, 0, some 32, 1, 0, 3, 1, 2, false, true, none, 924240, ⟨4, 0, 0, 1⟩, [3, 0, 10]⟩,
  ⟨0, 1, 0, some 36, 0, 0, 3, 1, 2, true, false, none, 924400, ⟨4, 0, 0, 1⟩, [3, 0, 12]⟩,
  ⟨0, 1, 0, some 37, 0, 0, 3, 2, 1, true, false, none, 924440, ⟨4, 0, 0, 2⟩, [3, 0, 12]⟩,
  ⟨0, 1, 0, some 38, 0, 0, 3, 0, 2, true, false, none, 924480, ⟨4, 0, 0, (-1)⟩, [3, 0, 12]⟩,
  ⟨0, 1, 0, some 39, 0, 0, 3, 1, 2, false, false, none, 924280, ⟨4, 0, 0, 2⟩, [3, 0, 13]⟩,
  ⟨0, 1, 0, some 42, 1, 0, 3, 1, 2, false, true, none, 924160, ⟨4, 0, 0, 2⟩, [3, 0, 14]⟩,
  ⟨0, 1, 0, some 43, 1, 0, 3, 2, 1, false, true, none, 924200, ⟨4, 0, 0, 3⟩, [3, 0, 14]⟩,
  ⟨0, 1, 0, some 44, 1, 0, 3, 0, 2, false, true, none, 924240, ⟨4, 0, 0, 0⟩, [3, 0, 14]⟩,
  ⟨0, 1, 0, some 45, 1, 0, 3, 1, 2, false, true, none, 924160, ⟨4, 0, 0, 2⟩, [3, 0, 15]⟩,
  ⟨0, 1, 0, some 46, 1, 0, 3, 2, 1, false, true, none, 924200, ⟨4, 0, 0, 3⟩, [3, 0, 15]⟩,
  ⟨0, 1, 0, some 47, 1, 0, 3, 0, 2, false, true, none, 924240, ⟨4, 0, 0, 0⟩, [3, 0, 15]⟩,
  ⟨0, 1, 0, some 51, 0, 0, 3, 0, 2, true, false, none, 924400, ⟨4, 0, 0, 0⟩, [3, 0, 17]⟩,
  ⟨0, 1, 0, some 52, 0, 0, 3, 1, 2, true, false, none, 924440, ⟨4, 0, 0, 1⟩, [3, 0, 17]⟩,
  ⟨0, 1, 0, some 53, 0, 0, 3, 2, 1, true, false, none, 924480, ⟨4, 0, 0, 2⟩, [3, 0, 17]⟩,
  ⟨0, 1, 0, some 55, 0, 0, 3, 1, 2, false, false, none, 924320, ⟨4, 0, 0, 2⟩, [3, 0, 18]⟩,
  ⟨0, 1, 0, some 57, 1, 0, 3, 0, 2, false, true, none, 924160, ⟨4, 0, 0, 1⟩, [3, 0, 19]⟩,
  ⟨0, 1, 0, some 58, 1, 0, 3, 1, 2, false, true, none, 924200, ⟨4, 0, 0, 2⟩, [3, 0, 19]⟩,
  ⟨0, 1, 0, some 59, 1, 0, 3, 2, 1, false, true, none, 924240, ⟨4, 0, 0, 3⟩, [3, 0, 19]⟩,
  ⟨0, 1, 0, some 60, 1, 0, 3, 0, 2, false, true, none, 924160, ⟨4, 0, 0, 1⟩, [3, 0, 20]⟩,
  ⟨0, 1, 0, some 61, 1, 0, 3, 1, 2, false, true, none, 924200, ⟨4, 0, 0, 2⟩, [3, 0, 20]⟩,
  ⟨0, 1, 0, some 62, 1, 0, 3, 2, 1, false, true, none, 924240, ⟨4, 0, 0, 3⟩, [3, 0, 20]⟩,
  ⟨0, 1, 0, some 0, 0, 1, 3, 1, 2, true, false, none, 924400, ⟨4, 0, 0, 11⟩, [3, 0, 0]⟩,
  ⟨0, 1, 0, some 1, 0, 1, 3, 2, 1, true, false, none, 924440, ⟨4, 0, 0, 12⟩, [3, 0, 0]⟩,
  ⟨0, 1, 0, some 2, 0, 1, 3, 0, 2, true, false, none, 924480, ⟨4, 0, 0, 9⟩, [3, 0, 0]⟩,
  ⟨0, 1, 0, some 3, 1, 1, 3, 1, 2, false, true, none, 924280, ⟨4, 0, 0, 12⟩, [3, 0, 1]⟩,
  ⟨0, 1, 0, some 4, 1, 1, 3, 2, 1, false, true, none, 924320, ⟨4, 0, 0, 13⟩, [3, 0, 1]⟩,
  ⟨0, 1, 0, some 5, 1, 1, 3, 0, 2, false, true, none, 924360, ⟨4, 0, 0, 10⟩, [3, 0, 1]⟩,
  ⟨0, 1, 0, some 6, 1, 1, 3, 1, 2, false, true, none, 924280, ⟨4, 0, 0, 12⟩, [3, 0, 2]⟩,
  ⟨0, 1, 0, some 7, 1, 1, 3, 2, 1, false, true, none, 924320, ⟨4, 0, 0, 13⟩, [3, 0, 2]⟩,
  ⟨0, 1, 0, some 8, 1, 1, 3, 0, 2, false, true, none, 924360, ⟨4, 0, 0, 10⟩, [3, 0, 2]⟩,
  ⟨0, 1, 0, some 9, 0, 1, 3, 1, 2, false, false, none, 924280, ⟨4, 0, 0, 12⟩, [3, 0, 3]⟩,
  ⟨0, 1, 0, some 10, 0, 1, 3, 2, 1, false, false, none, 924320, ⟨4, 0, 0, 13⟩, [3, 0, 3]⟩,
  ⟨0, 1, 0, some 11, 0, 1, 3, 0, 2, false, false, none, 924360, ⟨4, 0, 0, 10⟩, [3, 0, 3]⟩,
  ⟨0, 1, 0, some 12, 1, 1, 3, 1, 2, false, true, none, 924160, ⟨4, 0, 0, 12⟩, [3, 0, 4]⟩,
  ⟨0, 1, 0, some 13, 1, 1, 3, 2, 1, false, true, none, 924200, ⟨4, 0, 0, 13⟩, [3, 0, 4]⟩,
  ⟨0, 1, 0, some 14, 1, 1, 3, 0, 2, false, true, none, 924240, ⟨4, 0, 0, 10⟩, [3, 0, 4]⟩,
  ⟨0, 1, 0, some 15, 1, 1, 3, 1, 2, false, true, none, 924160, ⟨4, 0, 0, 12⟩, [3, 0, 5]⟩
]
private def anc_n2_1 : List Anchor2D := [
  ⟨0, 1, 0, some 16, 1, 1, 3, 2, 1, false, true, none, 924200, ⟨4, 0, 0, 13⟩, [3, 0, 5]⟩,
  ⟨0, 1, 0, some 17, 1, 1, 3, 0, 2, false, true, none, 924240, ⟨4, 0, 0, 10⟩, [3, 0, 5]⟩,
  ⟨0, 1, 0, some 21, 0, 1, 3, 0, 2, true, false, none, 924400, ⟨4, 0, 0, 10⟩, [3, 0, 7]⟩,
  ⟨0, 1, 0, some 22, 0, 1, 3, 1, 2, true, false, none, 924440, ⟨4, 0, 0, 11⟩, [3, 0, 7]⟩,
  ⟨0, 1, 0, some 23, 0, 1, 3, 2, 1, true, false, none, 924480, ⟨4, 0, 0, 12⟩, [3, 0, 7]⟩,
  ⟨0, 1, 0, some 27, 1, 1, 3, 0, 2, false, true, none, 924160, ⟨4, 0, 0, 11⟩, [3, 0, 9]⟩,
  ⟨0, 1, 0, some 28, 1, 1, 3, 1, 2, false, true, none, 924200, ⟨4, 0, 0, 12⟩, [3, 0, 9]⟩,
  ⟨0, 1, 0, some 29, 1, 1, 3, 2, 1, false, true, none, 924240, ⟨4, 0, 0, 13⟩, [3, 0, 9]⟩,
  ⟨0, 1, 0, some 30, 1, 1, 3, 0, 2, false, true, none, 924160, ⟨4, 0, 0, 11⟩, [3, 0, 10]⟩,
  ⟨0, 1, 0, some 31, 1, 1, 3, 1, 2, false, true, none, 924200, ⟨4, 0, 0, 12⟩, [3, 0, 10]⟩,
  ⟨0, 1, 0, some 32, 1, 1, 3, 2, 1, false, true, none, 924240, ⟨4, 0, 0, 13⟩, [3, 0, 10]⟩,
  ⟨0, 1, 0, some 36, 0, 1, 3, 2, 1, true, false, none, 924400, ⟨4, 0, 0, 13⟩, [3, 0, 12]⟩,
  ⟨0, 1, 0, some 37, 0, 1, 3, 0, 2, true, false, none, 924440, ⟨4, 0, 0, 10⟩, [3, 0, 12]⟩,
  ⟨0, 1, 0, some 38, 0, 1, 3, 1, 2, true, false, none, 924480, ⟨4, 0, 0, 11⟩, [3, 0, 12]⟩,
  ⟨0, 1, 0, some 42, 1, 1, 3, 2, 1, false, true, none, 924160, ⟨4, 0, 0, 14⟩, [3, 0, 14]⟩,
  ⟨0, 1, 0, some 43, 1, 1, 3, 0, 2, false, true, none, 924200, ⟨4, 0, 0, 11⟩, [3, 0, 14]⟩,
  ⟨0, 1, 0, some 44, 1, 1, 3, 1, 2, false, true, none, 924240, ⟨4, 0, 0, 12⟩, [3, 0, 14]⟩,
  ⟨0, 1, 0, some 45, 1, 1, 3, 2, 1, false, true, none, 924160, ⟨4, 0, 0, 14⟩, [3, 0, 15]⟩,
  ⟨0, 1, 0, some 46, 1, 1, 3, 0, 2, false, true, none, 924200, ⟨4, 0, 0, 11⟩, [3, 0, 15]⟩,
  ⟨0, 1, 0, some 47, 1, 1, 3, 1, 2, false, true, none, 924240, ⟨4, 0, 0, 12⟩, [3, 0, 15]⟩,
  ⟨0, 1, 0, some 51, 0, 1, 3, 1, 2, true, false, none, 924400, ⟨4, 0, 0, 12⟩, [3, 0, 17]⟩,
  ⟨0, 1, 0, some 52, 0, 1, 3, 2, 1, true, false, none, 924440, ⟨4, 0, 0, 13⟩, [3, 0, 17]⟩,
  ⟨0, 1, 0, some 53, 0, 1, 3, 0, 2, true, false, none, 924480, ⟨4, 0, 0, 10⟩, [3, 0, 17]⟩,
  ⟨0, 1, 0, some 57, 1, 1, 3, 1, 2, false, true, none, 924160, ⟨4, 0, 0, 13⟩, [3, 0, 19]⟩,
  ⟨0, 1, 0, some 58, 1, 1, 3, 2, 1, false, true, none, 924200, ⟨4, 0, 0, 14⟩, [3, 0, 19]⟩,
  ⟨0, 1, 0, some 59, 1, 1, 3, 0, 2, false, true, none, 924240, ⟨4, 0, 0, 11⟩, [3, 0, 19]⟩,
  ⟨0, 1, 0, some 60, 1, 1, 3, 1, 2, false, true, none, 924160, ⟨4, 0, 0, 13⟩, [3, 0, 20]⟩,
  ⟨0, 1, 0, some 61, 1, 1, 3, 2, 1, false, true, none, 924200, ⟨4, 0, 0, 14⟩, [3, 0, 20]⟩,
  ⟨0, 1, 0, some 62, 1, 1, 3, 0, 2, false, true, none, 924240, ⟨4, 0, 0, 11⟩, [3, 0, 20]⟩,
  ⟨2, 1, 2, some 2, 0, 0, 8, 0, 0, true, false, none, 924160, ⟨0, 0, 0, 0⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 2, 0, 0, 8, 3, 0, true, false, none, 924160, ⟨0, 0, 0, 4⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 2, 0, 0, 8, 6, 0, true, false, none, 924160, ⟨0, 0, 0, 8⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 3, 0, 0, 8, 1, 0, true, false, none, 924200, ⟨0, 0, 0, 1⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 3, 0, 0, 8, 4, 0, true, false, none, 924200, ⟨0, 0, 0, 5⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 3, 0, 0, 8, 7, 0, true, false, none, 924200, ⟨0, 0, 0, 9⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 4, 0, 0, 6, 2, 0, true, false, none, 924240, ⟨0, 0, 0, 2⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 4, 0, 0, 6, 5, 0, true, false, none, 924240, ⟨0, 0, 0, 6⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 12, 0, 0, 8, 0, 0, false, false, none, 924400, ⟨0, 0, 0, 0⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 12, 0, 0, 8, 3, 0, false, false, none, 924400, ⟨0, 0, 0, 4⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 12, 0, 0, 8, 6, 0, false, false, none, 924400, ⟨0, 0, 0, 8⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 13, 0, 0, 8, 1, 0, false, false, none, 924440, ⟨0, 0, 0, 1⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 13, 0, 0, 8, 4, 0, false, false, none, 924440, ⟨0, 0, 0, 5⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 13, 0, 0, 8, 7, 0, false, false, none, 924440, ⟨0, 0, 0, 9⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 14, 0, 0, 6, 2, 0, false, false, none, 924480, ⟨0, 0, 0, 2⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 14, 0, 0, 6, 5, 0, false, false, none, 924480, ⟨0, 0, 0, 6⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 15, 1, 0, 8, 0, 0, false, true, none, 924400, ⟨0, 0, 0, 0⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 15, 1, 0, 8, 3, 0, false, true, none, 924400, ⟨0, 0, 0, 4⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 15, 1, 0, 8, 6, 0, false, true, none, 924400, ⟨0, 0, 0, 8⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 16, 1, 0, 8, 1, 0, false, true, none, 924440, ⟨0, 0, 0, 1⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 16, 1, 0, 8, 4, 0, false, true, none, 924440, ⟨0, 0, 0, 5⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 16, 1, 0, 8, 7, 0, false, true, none, 924440, ⟨0, 0, 0, 9⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 17, 1, 0, 6, 2, 0, false, true, none, 924480, ⟨0, 0, 0, 2⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 17, 1, 0, 6, 5, 0, false, true, none, 924480, ⟨0, 0, 0, 6⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 21, 0, 0, 6, 2, 0, true, false, none, 924160, ⟨0, 0, 0, 3⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 21, 0, 0, 6, 5, 0, true, false, none, 924160, ⟨0, 0, 0, 7⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 22, 0, 0, 8, 0, 0, true, false, none, 924200, ⟨0, 0, 0, 0⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 22, 0, 0, 8, 3, 0, true, false, none, 924200, ⟨0, 0, 0, 4⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 22, 0, 0, 8, 6, 0, true, false, none, 924200, ⟨0, 0, 0, 8⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 23, 0, 0, 8, 1, 0, true, false, none, 924240, ⟨0, 0, 0, 1⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 23, 0, 0, 8, 4, 0, true, false, none, 924240, ⟨0, 0, 0, 5⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 23, 0, 0, 8, 7, 0, true, false, none, 924240, ⟨0, 0, 0, 9⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 29, 0, 0, 6, 2, 0, false, false, none, 924400, ⟨0, 0, 0, 3⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 29, 0, 0, 6, 5, 0, false, false, none, 924400, ⟨0, 0, 0, 7⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 30, 0, 0, 8, 0, 0, false, false, none, 924440, ⟨0, 0, 0, 0⟩, [18, 1, 20]⟩
]
private def anc_n2_2 : List Anchor2D := [
  ⟨2, 1, 2, some 30, 0, 0, 8, 3, 0, false, false, none, 924440, ⟨0, 0, 0, 4⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 30, 0, 0, 8, 6, 0, false, false, none, 924440, ⟨0, 0, 0, 8⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 31, 0, 0, 8, 1, 0, false, false, none, 924480, ⟨0, 0, 0, 1⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 31, 0, 0, 8, 4, 0, false, false, none, 924480, ⟨0, 0, 0, 5⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 31, 0, 0, 8, 7, 0, false, false, none, 924480, ⟨0, 0, 0, 9⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 32, 1, 0, 6, 2, 0, false, true, none, 924400, ⟨0, 0, 0, 3⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 32, 1, 0, 6, 5, 0, false, true, none, 924400, ⟨0, 0, 0, 7⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 33, 1, 0, 8, 0, 0, false, true, none, 924440, ⟨0, 0, 0, 0⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 33, 1, 0, 8, 3, 0, false, true, none, 924440, ⟨0, 0, 0, 4⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 33, 1, 0, 8, 6, 0, false, true, none, 924440, ⟨0, 0, 0, 8⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 34, 1, 0, 8, 1, 0, false, true, none, 924480, ⟨0, 0, 0, 1⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 34, 1, 0, 8, 4, 0, false, true, none, 924480, ⟨0, 0, 0, 5⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 34, 1, 0, 8, 7, 0, false, true, none, 924480, ⟨0, 0, 0, 9⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 38, 0, 0, 8, 1, 0, true, false, none, 924160, ⟨0, 0, 0, 2⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 38, 0, 0, 8, 4, 0, true, false, none, 924160, ⟨0, 0, 0, 6⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 38, 0, 0, 8, 7, 0, true, false, none, 924160, ⟨0, 0, 0, 10⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 39, 0, 0, 6, 2, 0, true, false, none, 924200, ⟨0, 0, 0, 3⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 39, 0, 0, 6, 5, 0, true, false, none, 924200, ⟨0, 0, 0, 7⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 40, 0, 0, 8, 0, 0, true, false, none, 924240, ⟨0, 0, 0, 0⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 40, 0, 0, 8, 3, 0, true, false, none, 924240, ⟨0, 0, 0, 4⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 40, 0, 0, 8, 6, 0, true, false, none, 924240, ⟨0, 0, 0, 8⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 46, 0, 0, 8, 1, 0, false, false, none, 924400, ⟨0, 0, 0, 2⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 46, 0, 0, 8, 4, 0, false, false, none, 924400, ⟨0, 0, 0, 6⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 46, 0, 0, 8, 7, 0, false, false, none, 924400, ⟨0, 0, 0, 10⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 47, 0, 0, 6, 2, 0, false, false, none, 924440, ⟨0, 0, 0, 3⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 47, 0, 0, 6, 5, 0, false, false, none, 924440, ⟨0, 0, 0, 7⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 48, 0, 0, 8, 0, 0, false, false, none, 924480, ⟨0, 0, 0, 0⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 48, 0, 0, 8, 3, 0, false, false, none, 924480, ⟨0, 0, 0, 4⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 48, 0, 0, 8, 6, 0, false, false, none, 924480, ⟨0, 0, 0, 8⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 49, 1, 0, 8, 1, 0, false, true, none, 924400, ⟨0, 0, 0, 2⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 49, 1, 0, 8, 4, 0, false, true, none, 924400, ⟨0, 0, 0, 6⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 49, 1, 0, 8, 7, 0, false, true, none, 924400, ⟨0, 0, 0, 10⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 50, 1, 0, 6, 2, 0, false, true, none, 924440, ⟨0, 0, 0, 3⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 50, 1, 0, 6, 5, 0, false, true, none, 924440, ⟨0, 0, 0, 7⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 51, 1, 0, 8, 0, 0, false, true, none, 924480, ⟨0, 0, 0, 0⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 51, 1, 0, 8, 3, 0, false, true, none, 924480, ⟨0, 0, 0, 4⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 51, 1, 0, 8, 6, 0, false, true, none, 924480, ⟨0, 0, 0, 8⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 55, 0, 0, 8, 0, 0, true, false, none, 924160, ⟨0, 0, 0, 1⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 55, 0, 0, 8, 3, 0, true, false, none, 924160, ⟨0, 0, 0, 5⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 55, 0, 0, 8, 6, 0, true, false, none, 924160, ⟨0, 0, 0, 9⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 56, 0, 0, 8, 1, 0, true, false, none, 924200, ⟨0, 0, 0, 2⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 56, 0, 0, 8, 4, 0, true, false, none, 924200, ⟨0, 0, 0, 6⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 56, 0, 0, 8, 7, 0, true, false, none, 924200, ⟨0, 0, 0, 10⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 57, 0, 0, 6, 2, 0, true, false, none, 924240, ⟨0, 0, 0, 3⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 57, 0, 0, 6, 5, 0, true, false, none, 924240, ⟨0, 0, 0, 7⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 63, 0, 0, 8, 0, 0, false, false, none, 924400, ⟨0, 0, 0, 1⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 63, 0, 0, 8, 3, 0, false, false, none, 924400, ⟨0, 0, 0, 5⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 63, 0, 0, 8, 6, 0, false, false, none, 924400, ⟨0, 0, 0, 9⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 64, 0, 0, 8, 1, 0, false, false, none, 924440, ⟨0, 0, 0, 2⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 64, 0, 0, 8, 4, 0, false, false, none, 924440, ⟨0, 0, 0, 6⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 64, 0, 0, 8, 7, 0, false, false, none, 924440, ⟨0, 0, 0, 10⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 65, 0, 0, 6, 2, 0, false, false, none, 924480, ⟨0, 0, 0, 3⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 65, 0, 0, 6, 5, 0, false, false, none, 924480, ⟨0, 0, 0, 7⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 66, 1, 0, 8, 0, 0, false, true, none, 924400, ⟨0, 0, 0, 1⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 66, 1, 0, 8, 3, 0, false, true, none, 924400, ⟨0, 0, 0, 5⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 66, 1, 0, 8, 6, 0, false, true, none, 924400, ⟨0, 0, 0, 9⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 67, 1, 0, 8, 1, 0, false, true, none, 924440, ⟨0, 0, 0, 2⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 67, 1, 0, 8, 4, 0, false, true, none, 924440, ⟨0, 0, 0, 6⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 67, 1, 0, 8, 7, 0, false, true, none, 924440, ⟨0, 0, 0, 10⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 68, 1, 0, 6, 2, 0, false, true, none, 924480, ⟨0, 0, 0, 3⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 68, 1, 0, 6, 5, 0, false, true, none, 924480, ⟨0, 0, 0, 7⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 2, 0, 1, 8, 1, 0, true, false, none, 924160, ⟨0, 0, 0, 12⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 2, 0, 1, 8, 4, 0, true, false, none, 924160, ⟨0, 0, 0, 16⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 2, 0, 1, 8, 7, 0, true, false, none, 924160, ⟨0, 0, 0, 20⟩, [18, 1, 2]⟩
]
private def anc_n2_3 : List Anchor2D := [
  ⟨2, 1, 2, some 3, 0, 1, 6, 2, 0, true, false, none, 924200, ⟨0, 0, 0, 13⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 3, 0, 1, 6, 5, 0, true, false, none, 924200, ⟨0, 0, 0, 17⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 4, 0, 1, 8, 0, 0, true, false, none, 924240, ⟨0, 0, 0, 10⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 4, 0, 1, 8, 3, 0, true, false, none, 924240, ⟨0, 0, 0, 14⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 4, 0, 1, 8, 6, 0, true, false, none, 924240, ⟨0, 0, 0, 18⟩, [18, 1, 2]⟩,
  ⟨2, 1, 2, some 12, 0, 1, 8, 1, 0, false, false, none, 924400, ⟨0, 0, 0, 12⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 12, 0, 1, 8, 4, 0, false, false, none, 924400, ⟨0, 0, 0, 16⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 12, 0, 1, 8, 7, 0, false, false, none, 924400, ⟨0, 0, 0, 20⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 13, 0, 1, 6, 2, 0, false, false, none, 924440, ⟨0, 0, 0, 13⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 13, 0, 1, 6, 5, 0, false, false, none, 924440, ⟨0, 0, 0, 17⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 14, 0, 1, 8, 0, 0, false, false, none, 924480, ⟨0, 0, 0, 10⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 14, 0, 1, 8, 3, 0, false, false, none, 924480, ⟨0, 0, 0, 14⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 14, 0, 1, 8, 6, 0, false, false, none, 924480, ⟨0, 0, 0, 18⟩, [18, 1, 9]⟩,
  ⟨2, 1, 2, some 15, 1, 1, 8, 1, 0, false, true, none, 924400, ⟨0, 0, 0, 12⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 15, 1, 1, 8, 4, 0, false, true, none, 924400, ⟨0, 0, 0, 16⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 15, 1, 1, 8, 7, 0, false, true, none, 924400, ⟨0, 0, 0, 20⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 16, 1, 1, 6, 2, 0, false, true, none, 924440, ⟨0, 0, 0, 13⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 16, 1, 1, 6, 5, 0, false, true, none, 924440, ⟨0, 0, 0, 17⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 17, 1, 1, 8, 0, 0, false, true, none, 924480, ⟨0, 0, 0, 10⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 17, 1, 1, 8, 3, 0, false, true, none, 924480, ⟨0, 0, 0, 14⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 17, 1, 1, 8, 6, 0, false, true, none, 924480, ⟨0, 0, 0, 18⟩, [18, 1, 10]⟩,
  ⟨2, 1, 2, some 21, 0, 1, 8, 0, 0, true, false, none, 924160, ⟨0, 0, 0, 11⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 21, 0, 1, 8, 3, 0, true, false, none, 924160, ⟨0, 0, 0, 15⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 21, 0, 1, 8, 6, 0, true, false, none, 924160, ⟨0, 0, 0, 19⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 22, 0, 1, 8, 1, 0, true, false, none, 924200, ⟨0, 0, 0, 12⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 22, 0, 1, 8, 4, 0, true, false, none, 924200, ⟨0, 0, 0, 16⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 22, 0, 1, 8, 7, 0, true, false, none, 924200, ⟨0, 0, 0, 20⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 23, 0, 1, 6, 2, 0, true, false, none, 924240, ⟨0, 0, 0, 13⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 23, 0, 1, 6, 5, 0, true, false, none, 924240, ⟨0, 0, 0, 17⟩, [18, 1, 14]⟩,
  ⟨2, 1, 2, some 29, 0, 1, 8, 0, 0, false, false, none, 924400, ⟨0, 0, 0, 11⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 29, 0, 1, 8, 3, 0, false, false, none, 924400, ⟨0, 0, 0, 15⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 29, 0, 1, 8, 6, 0, false, false, none, 924400, ⟨0, 0, 0, 19⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 30, 0, 1, 8, 1, 0, false, false, none, 924440, ⟨0, 0, 0, 12⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 30, 0, 1, 8, 4, 0, false, false, none, 924440, ⟨0, 0, 0, 16⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 31, 0, 1, 6, 2, 0, false, false, none, 924480, ⟨0, 0, 0, 13⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 31, 0, 1, 6, 5, 0, false, false, none, 924480, ⟨0, 0, 0, 17⟩, [18, 1, 20]⟩,
  ⟨2, 1, 2, some 32, 1, 1, 8, 0, 0, false, true, none, 924400, ⟨0, 0, 0, 11⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 32, 1, 1, 8, 3, 0, false, true, none, 924400, ⟨0, 0, 0, 15⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 32, 1, 1, 8, 6, 0, false, true, none, 924400, ⟨0, 0, 0, 19⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 33, 1, 1, 8, 1, 0, false, true, none, 924440, ⟨0, 0, 0, 12⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 33, 1, 1, 8, 4, 0, false, true, none, 924440, ⟨0, 0, 0, 16⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 34, 1, 1, 6, 2, 0, false, true, none, 924480, ⟨0, 0, 0, 13⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 34, 1, 1, 6, 5, 0, false, true, none, 924480, ⟨0, 0, 0, 17⟩, [18, 1, 21]⟩,
  ⟨2, 1, 2, some 38, 0, 1, 6, 2, 0, true, false, none, 924160, ⟨0, 0, 0, 14⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 38, 0, 1, 6, 5, 0, true, false, none, 924160, ⟨0, 0, 0, 18⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 39, 0, 1, 8, 0, 0, true, false, none, 924200, ⟨0, 0, 0, 11⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 39, 0, 1, 8, 3, 0, true, false, none, 924200, ⟨0, 0, 0, 15⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 39, 0, 1, 8, 6, 0, true, false, none, 924200, ⟨0, 0, 0, 19⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 40, 0, 1, 8, 1, 0, true, false, none, 924240, ⟨0, 0, 0, 12⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 40, 0, 1, 8, 4, 0, true, false, none, 924240, ⟨0, 0, 0, 16⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 40, 0, 1, 8, 7, 0, true, false, none, 924240, ⟨0, 0, 0, 20⟩, [18, 1, 25]⟩,
  ⟨2, 1, 2, some 46, 0, 1, 6, 2, 0, false, false, none, 924400, ⟨0, 0, 0, 14⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 46, 0, 1, 6, 5, 0, false, false, none, 924400, ⟨0, 0, 0, 18⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 47, 0, 1, 8, 0, 0, false, false, none, 924440, ⟨0, 0, 0, 11⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 47, 0, 1, 8, 3, 0, false, false, none, 924440, ⟨0, 0, 0, 15⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 47, 0, 1, 8, 6, 0, false, false, none, 924440, ⟨0, 0, 0, 19⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 48, 0, 1, 8, 1, 0, false, false, none, 924480, ⟨0, 0, 0, 12⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 48, 0, 1, 8, 4, 0, false, false, none, 924480, ⟨0, 0, 0, 16⟩, [18, 1, 31]⟩,
  ⟨2, 1, 2, some 49, 1, 1, 6, 2, 0, false, true, none, 924400, ⟨0, 0, 0, 14⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 49, 1, 1, 6, 5, 0, false, true, none, 924400, ⟨0, 0, 0, 18⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 50, 1, 1, 8, 0, 0, false, true, none, 924440, ⟨0, 0, 0, 11⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 50, 1, 1, 8, 3, 0, false, true, none, 924440, ⟨0, 0, 0, 15⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 50, 1, 1, 8, 6, 0, false, true, none, 924440, ⟨0, 0, 0, 19⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 51, 1, 1, 8, 1, 0, false, true, none, 924480, ⟨0, 0, 0, 12⟩, [18, 1, 32]⟩
]
private def anc_n2_4 : List Anchor2D := [
  ⟨2, 1, 2, some 51, 1, 1, 8, 4, 0, false, true, none, 924480, ⟨0, 0, 0, 16⟩, [18, 1, 32]⟩,
  ⟨2, 1, 2, some 55, 0, 1, 8, 1, 0, true, false, none, 924160, ⟨0, 0, 0, 13⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 55, 0, 1, 8, 4, 0, true, false, none, 924160, ⟨0, 0, 0, 17⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 55, 0, 1, 8, 7, 0, true, false, none, 924160, ⟨0, 0, 0, 21⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 56, 0, 1, 6, 2, 0, true, false, none, 924200, ⟨0, 0, 0, 14⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 56, 0, 1, 6, 5, 0, true, false, none, 924200, ⟨0, 0, 0, 18⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 57, 0, 1, 8, 0, 0, true, false, none, 924240, ⟨0, 0, 0, 11⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 57, 0, 1, 8, 3, 0, true, false, none, 924240, ⟨0, 0, 0, 15⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 57, 0, 1, 8, 6, 0, true, false, none, 924240, ⟨0, 0, 0, 19⟩, [18, 1, 36]⟩,
  ⟨2, 1, 2, some 63, 0, 1, 8, 1, 0, false, false, none, 924400, ⟨0, 0, 0, 13⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 63, 0, 1, 8, 4, 0, false, false, none, 924400, ⟨0, 0, 0, 17⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 64, 0, 1, 6, 2, 0, false, false, none, 924440, ⟨0, 0, 0, 14⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 64, 0, 1, 6, 5, 0, false, false, none, 924440, ⟨0, 0, 0, 18⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 65, 0, 1, 8, 0, 0, false, false, none, 924480, ⟨0, 0, 0, 11⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 65, 0, 1, 8, 3, 0, false, false, none, 924480, ⟨0, 0, 0, 15⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 65, 0, 1, 8, 6, 0, false, false, none, 924480, ⟨0, 0, 0, 19⟩, [18, 1, 42]⟩,
  ⟨2, 1, 2, some 66, 1, 1, 8, 1, 0, false, true, none, 924400, ⟨0, 0, 0, 13⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 66, 1, 1, 8, 4, 0, false, true, none, 924400, ⟨0, 0, 0, 17⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 67, 1, 1, 6, 2, 0, false, true, none, 924440, ⟨0, 0, 0, 14⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 67, 1, 1, 6, 5, 0, false, true, none, 924440, ⟨0, 0, 0, 18⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 68, 1, 1, 8, 0, 0, false, true, none, 924480, ⟨0, 0, 0, 11⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 68, 1, 1, 8, 3, 0, false, true, none, 924480, ⟨0, 0, 0, 15⟩, [18, 1, 43]⟩,
  ⟨2, 1, 2, some 68, 1, 1, 8, 6, 0, false, true, none, 924480, ⟨0, 0, 0, 19⟩, [18, 1, 43]⟩,
  ⟨4, 1, 0, some 0, 0, 0, 3, 0, 5, true, false, none, 924280, ⟨2, 0, 0, 0⟩, [3, 0, 0]⟩,
  ⟨4, 1, 0, some 1, 0, 0, 3, 2, 4, true, false, none, 924320, ⟨2, 0, 0, 1⟩, [3, 0, 0]⟩,
  ⟨4, 1, 0, some 2, 0, 0, 3, 1, 4, true, false, none, 924360, ⟨2, 0, 0, 0⟩, [3, 0, 0]⟩,
  ⟨4, 1, 0, some 3, 0, 0, 2, 0, 7, false, false, none, 167772174, ⟨3, 0, 48, 0⟩, [3, 0, 1]⟩,
  ⟨4, 1, 0, some 3, 1, 0, 2, 0, 7, true, false, none, 167772174, ⟨3, 0, 48, 0⟩, [3, 0, 1]⟩,
  ⟨4, 1, 0, some 4, 0, 0, 2, 0, 7, false, false, none, 167772174, ⟨3, 0, 48, 1⟩, [3, 0, 2]⟩,
  ⟨4, 1, 0, some 4, 1, 0, 2, 0, 7, true, false, none, 167772174, ⟨3, 0, 48, 1⟩, [3, 0, 2]⟩,
  ⟨4, 1, 0, some 5, 0, 0, 2, 0, 7, false, false, none, 167772174, ⟨3, 0, 48, 2⟩, [3, 0, 3]⟩,
  ⟨4, 1, 0, some 5, 1, 0, 2, 0, 7, true, false, none, 167772174, ⟨3, 0, 48, 2⟩, [3, 0, 3]⟩,
  ⟨4, 1, 0, some 6, 0, 0, 3, 0, 5, false, false, none, 924160, ⟨2, 0, 0, 0⟩, [3, 0, 4]⟩,
  ⟨4, 1, 0, some 7, 0, 0, 3, 2, 4, false, false, none, 924200, ⟨2, 0, 0, 1⟩, [3, 0, 4]⟩,
  ⟨4, 1, 0, some 8, 0, 0, 3, 1, 4, false, false, none, 924240, ⟨2, 0, 0, 0⟩, [3, 0, 4]⟩,
  ⟨4, 1, 0, some 10, 0, 0, 3, 0, 5, true, false, none, 924320, ⟨2, 0, 0, 0⟩, [3, 0, 5]⟩,
  ⟨4, 1, 0, some 11, 0, 0, 3, 2, 4, true, false, none, 924360, ⟨2, 0, 0, 1⟩, [3, 0, 5]⟩,
  ⟨4, 1, 0, some 0, 0, 1, 3, 2, 4, true, false, none, 924280, ⟨2, 0, 0, 12⟩, [3, 0, 0]⟩,
  ⟨4, 1, 0, some 1, 0, 1, 3, 1, 4, true, false, none, 924320, ⟨2, 0, 0, 11⟩, [3, 0, 0]⟩,
  ⟨4, 1, 0, some 2, 0, 1, 3, 0, 5, true, false, none, 924360, ⟨2, 0, 0, 10⟩, [3, 0, 0]⟩,
  ⟨4, 1, 0, some 3, 0, 1, 2, 0, 7, false, false, none, 167772174, ⟨3, 0, 48, 24⟩, [3, 0, 1]⟩,
  ⟨4, 1, 0, some 3, 1, 1, 2, 0, 7, true, false, none, 167772174, ⟨3, 0, 48, 24⟩, [3, 0, 1]⟩,
  ⟨4, 1, 0, some 4, 0, 1, 2, 0, 7, false, false, none, 167772174, ⟨3, 0, 48, 25⟩, [3, 0, 2]⟩,
  ⟨4, 1, 0, some 4, 1, 1, 2, 0, 7, true, false, none, 167772174, ⟨3, 0, 48, 25⟩, [3, 0, 2]⟩,
  ⟨4, 1, 0, some 5, 0, 1, 2, 0, 7, false, false, none, 167772174, ⟨3, 0, 48, 26⟩, [3, 0, 3]⟩,
  ⟨4, 1, 0, some 5, 1, 1, 2, 0, 7, true, false, none, 167772174, ⟨3, 0, 48, 26⟩, [3, 0, 3]⟩,
  ⟨4, 1, 0, some 6, 0, 1, 3, 2, 4, false, false, none, 924160, ⟨2, 0, 0, 12⟩, [3, 0, 4]⟩,
  ⟨4, 1, 0, some 7, 0, 1, 3, 1, 4, false, false, none, 924200, ⟨2, 0, 0, 11⟩, [3, 0, 4]⟩,
  ⟨4, 1, 0, some 8, 0, 1, 3, 0, 5, false, false, none, 924240, ⟨2, 0, 0, 10⟩, [3, 0, 4]⟩,
  ⟨6, 1, 5, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 1⟩, [2, 3]⟩,
  ⟨6, 1, 5, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 1⟩, [2, 3]⟩,
  ⟨6, 1, 9, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 3⟩, [2, 7]⟩,
  ⟨6, 1, 9, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 3⟩, [2, 7]⟩,
  ⟨6, 1, 12, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 4⟩, [2, 10]⟩,
  ⟨6, 1, 12, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 4⟩, [2, 10]⟩,
  ⟨6, 1, 13, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 5⟩, [2, 11]⟩,
  ⟨6, 1, 13, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 5⟩, [2, 11]⟩,
  ⟨6, 1, 16, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 6⟩, [2, 14]⟩,
  ⟨6, 1, 16, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 6⟩, [2, 14]⟩,
  ⟨6, 1, 17, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 7⟩, [2, 15]⟩,
  ⟨6, 1, 17, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 7⟩, [2, 15]⟩,
  ⟨6, 1, 20, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 8⟩, [2, 18]⟩,
  ⟨6, 1, 20, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 8⟩, [2, 18]⟩,
  ⟨6, 1, 21, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 9⟩, [2, 19]⟩
]
private def anc_n2_5 : List Anchor2D := [
  ⟨6, 1, 21, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 9⟩, [2, 19]⟩,
  ⟨6, 1, 24, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 10⟩, [2, 22]⟩,
  ⟨6, 1, 24, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 10⟩, [2, 22]⟩,
  ⟨6, 1, 25, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 11⟩, [2, 23]⟩,
  ⟨6, 1, 25, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 11⟩, [2, 23]⟩,
  ⟨6, 1, 28, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 12⟩, [2, 26]⟩,
  ⟨6, 1, 28, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 12⟩, [2, 26]⟩,
  ⟨6, 1, 29, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 13⟩, [2, 27]⟩,
  ⟨6, 1, 29, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 13⟩, [2, 27]⟩,
  ⟨6, 1, 32, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 14⟩, [2, 30]⟩,
  ⟨6, 1, 32, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 14⟩, [2, 30]⟩,
  ⟨6, 1, 35, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 15⟩, [2, 32]⟩,
  ⟨6, 1, 35, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 15⟩, [2, 32]⟩,
  ⟨6, 1, 2, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 16⟩, [2, 1]⟩,
  ⟨6, 1, 2, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 16⟩, [2, 1]⟩,
  ⟨6, 1, 5, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 17⟩, [2, 3]⟩,
  ⟨6, 1, 5, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 17⟩, [2, 3]⟩,
  ⟨6, 1, 8, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 18⟩, [2, 6]⟩,
  ⟨6, 1, 8, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 18⟩, [2, 6]⟩,
  ⟨6, 1, 9, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 19⟩, [2, 7]⟩,
  ⟨6, 1, 9, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 19⟩, [2, 7]⟩,
  ⟨6, 1, 12, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 20⟩, [2, 10]⟩,
  ⟨6, 1, 12, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 20⟩, [2, 10]⟩,
  ⟨6, 1, 13, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 21⟩, [2, 11]⟩,
  ⟨6, 1, 13, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 21⟩, [2, 11]⟩,
  ⟨6, 1, 16, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 22⟩, [2, 14]⟩,
  ⟨6, 1, 16, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 22⟩, [2, 14]⟩,
  ⟨6, 1, 17, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 23⟩, [2, 15]⟩,
  ⟨6, 1, 17, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 23⟩, [2, 15]⟩,
  ⟨6, 1, 20, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 24⟩, [2, 18]⟩,
  ⟨6, 1, 20, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 24⟩, [2, 18]⟩,
  ⟨6, 1, 21, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 25⟩, [2, 19]⟩,
  ⟨6, 1, 21, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 25⟩, [2, 19]⟩,
  ⟨6, 1, 24, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 26⟩, [2, 22]⟩,
  ⟨6, 1, 24, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 26⟩, [2, 22]⟩,
  ⟨6, 1, 25, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 27⟩, [2, 23]⟩,
  ⟨6, 1, 25, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 27⟩, [2, 23]⟩,
  ⟨6, 1, 28, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 28⟩, [2, 26]⟩,
  ⟨6, 1, 28, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 28⟩, [2, 26]⟩,
  ⟨6, 1, 29, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 29⟩, [2, 27]⟩,
  ⟨6, 1, 29, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 29⟩, [2, 27]⟩,
  ⟨6, 1, 32, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 30⟩, [2, 30]⟩,
  ⟨6, 1, 32, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 30⟩, [2, 30]⟩,
  ⟨6, 1, 35, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 31⟩, [2, 32]⟩,
  ⟨6, 1, 35, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 31⟩, [2, 32]⟩,
  ⟨7, 1, 5, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 1⟩, [2, 3]⟩,
  ⟨7, 1, 5, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 1⟩, [2, 3]⟩,
  ⟨7, 1, 8, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 3⟩, [2, 6]⟩,
  ⟨7, 1, 8, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 3⟩, [2, 6]⟩,
  ⟨7, 1, 10, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 4⟩, [2, 8]⟩,
  ⟨7, 1, 11, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 5⟩, [2, 9]⟩,
  ⟨7, 1, 11, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 5⟩, [2, 9]⟩,
  ⟨7, 1, 13, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 6⟩, [2, 11]⟩,
  ⟨7, 1, 14, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 7⟩, [2, 12]⟩,
  ⟨7, 1, 14, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 7⟩, [2, 12]⟩,
  ⟨7, 1, 16, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 8⟩, [2, 14]⟩,
  ⟨7, 1, 17, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 9⟩, [2, 15]⟩,
  ⟨7, 1, 17, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 9⟩, [2, 15]⟩,
  ⟨7, 1, 19, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 10⟩, [2, 17]⟩,
  ⟨7, 1, 20, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 11⟩, [2, 18]⟩,
  ⟨7, 1, 20, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 11⟩, [2, 18]⟩,
  ⟨7, 1, 22, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 12⟩, [2, 20]⟩,
  ⟨7, 1, 23, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 13⟩, [2, 21]⟩,
  ⟨7, 1, 23, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 13⟩, [2, 21]⟩
]
private def anc_n2_6 : List Anchor2D := [
  ⟨7, 1, 25, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 14⟩, [2, 23]⟩,
  ⟨7, 1, 28, none, 0, 0, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 15⟩, [2, 25]⟩,
  ⟨7, 1, 28, none, 1, 0, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 15⟩, [2, 25]⟩,
  ⟨7, 1, 2, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 16⟩, [2, 1]⟩,
  ⟨7, 1, 5, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 17⟩, [2, 3]⟩,
  ⟨7, 1, 5, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 17⟩, [2, 3]⟩,
  ⟨7, 1, 7, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 18⟩, [2, 5]⟩,
  ⟨7, 1, 8, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 19⟩, [2, 6]⟩,
  ⟨7, 1, 8, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 19⟩, [2, 6]⟩,
  ⟨7, 1, 10, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 20⟩, [2, 8]⟩,
  ⟨7, 1, 11, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 21⟩, [2, 9]⟩,
  ⟨7, 1, 11, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 21⟩, [2, 9]⟩,
  ⟨7, 1, 13, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 22⟩, [2, 11]⟩,
  ⟨7, 1, 14, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 23⟩, [2, 12]⟩,
  ⟨7, 1, 14, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 23⟩, [2, 12]⟩,
  ⟨7, 1, 16, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 24⟩, [2, 14]⟩,
  ⟨7, 1, 17, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 25⟩, [2, 15]⟩,
  ⟨7, 1, 17, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 25⟩, [2, 15]⟩,
  ⟨7, 1, 19, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 26⟩, [2, 17]⟩,
  ⟨7, 1, 20, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 27⟩, [2, 18]⟩,
  ⟨7, 1, 20, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 27⟩, [2, 18]⟩,
  ⟨7, 1, 22, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 28⟩, [2, 20]⟩,
  ⟨7, 1, 23, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 29⟩, [2, 21]⟩,
  ⟨7, 1, 25, none, 1, 1, 1, 0, 0, true, false, none, 41, ⟨0, 0, 32, 30⟩, [2, 23]⟩,
  ⟨7, 1, 28, none, 0, 1, 1, 0, 0, false, false, none, 41, ⟨0, 0, 32, 31⟩, [2, 25]⟩
]
private def as_n2_0 : List ModAddrSpec := [
  ⟨47, [0], 1, some 0⟩,
  ⟨43, [0], 1, some 1⟩,
  ⟨43, [0], 1, some 2⟩,
  ⟨43, [0], 1, some 3⟩,
  ⟨47, [0], 1, some 4⟩,
  ⟨43, [0], 1, some 5⟩,
  ⟨50, [0], 1, some 0⟩,
  ⟨47, [0], 1, some 1⟩,
  ⟨50, [0], 1, some 2⟩,
  ⟨50, [0], 1, some 3⟩,
  ⟨50, [0], 1, some 4⟩,
  ⟨47, [0], 1, some 5⟩,
  ⟨52, [0], 1, some 0⟩,
  ⟨52, [0], 1, some 1⟩,
  ⟨47, [0], 1, some 2⟩,
  ⟨47, [0], 1, some 3⟩,
  ⟨52, [0], 1, some 4⟩,
  ⟨52, [0], 1, some 5⟩,
  ⟨56, [0], 1, some 0⟩,
  ⟨56, [0], 1, some 4⟩,
  ⟨56, [0], 1, some 1⟩,
  ⟨56, [0], 1, some 5⟩,
  ⟨56, [0], 1, some 2⟩,
  ⟨56, [0], 1, some 3⟩,
  ⟨63, [0], 1, some 0⟩,
  ⟨59, [0], 1, some 1⟩,
  ⟨59, [0], 1, some 2⟩,
  ⟨59, [0], 1, some 3⟩,
  ⟨63, [0], 1, some 4⟩,
  ⟨59, [0], 1, some 5⟩,
  ⟨65, [0], 1, some 0⟩,
  ⟨63, [0], 1, some 1⟩,
  ⟨65, [0], 1, some 2⟩,
  ⟨65, [0], 1, some 3⟩,
  ⟨65, [0], 1, some 4⟩,
  ⟨63, [0], 1, some 5⟩,
  ⟨67, [0], 1, some 0⟩,
  ⟨67, [0], 1, some 1⟩,
  ⟨63, [0], 1, some 2⟩,
  ⟨63, [0], 1, some 3⟩,
  ⟨67, [0], 1, some 4⟩,
  ⟨67, [0], 1, some 5⟩,
  ⟨71, [0], 1, some 0⟩,
  ⟨71, [0], 1, some 4⟩,
  ⟨71, [0], 1, some 1⟩,
  ⟨71, [0], 1, some 5⟩,
  ⟨71, [0], 1, some 2⟩,
  ⟨71, [0], 1, some 3⟩,
  ⟨77, [0], 1, some 0⟩,
  ⟨77, [0], 1, some 1⟩,
  ⟨79, [0], 1, some 2⟩,
  ⟨79, [0], 1, some 3⟩,
  ⟨77, [0], 1, some 4⟩,
  ⟨77, [0], 1, some 5⟩,
  ⟨79, [0], 1, some 0⟩,
  ⟨80, [0], 1, some 1⟩,
  ⟨80, [0], 1, some 2⟩,
  ⟨80, [0], 1, some 3⟩,
  ⟨79, [0], 1, some 4⟩,
  ⟨80, [0], 1, some 5⟩,
  ⟨81, [0], 1, some 0⟩,
  ⟨79, [0], 1, some 1⟩,
  ⟨81, [0], 1, some 2⟩,
  ⟨81, [0], 1, some 3⟩,
  ⟨81, [0], 1, some 4⟩,
  ⟨79, [0], 1, some 5⟩,
  ⟨83, [0], 1, some 2⟩,
  ⟨83, [0], 1, some 3⟩,
  ⟨83, [0], 1, some 0⟩,
  ⟨83, [0], 1, some 4⟩,
  ⟨83, [0], 1, some 1⟩,
  ⟨83, [0], 1, some 5⟩,
  ⟨89, [0], 1, some 0⟩,
  ⟨91, [0], 1, some 1⟩,
  ⟨89, [0], 1, some 2⟩,
  ⟨89, [0], 1, some 3⟩,
  ⟨89, [0], 1, some 4⟩,
  ⟨91, [0], 1, some 5⟩,
  ⟨92, [0], 1, some 0⟩,
  ⟨92, [0], 1, some 1⟩,
  ⟨91, [0], 1, some 2⟩,
  ⟨91, [0], 1, some 3⟩,
  ⟨92, [0], 1, some 4⟩,
  ⟨92, [0], 1, some 5⟩,
  ⟨91, [0], 1, some 0⟩,
  ⟨93, [0], 1, some 1⟩,
  ⟨93, [0], 1, some 2⟩,
  ⟨93, [0], 1, some 3⟩,
  ⟨91, [0], 1, some 4⟩,
  ⟨93, [0], 1, some 5⟩,
  ⟨95, [0], 1, some 1⟩,
  ⟨95, [0], 1, some 5⟩,
  ⟨95, [0], 1, some 2⟩,
  ⟨95, [0], 1, some 3⟩,
  ⟨95, [0], 1, some 0⟩,
  ⟨95, [0], 1, some 4⟩,
  ⟨103, [0], 1, some 0⟩,
  ⟨101, [0], 1, some 1⟩,
  ⟨101, [0], 1, some 2⟩,
  ⟨101, [0], 1, some 3⟩,
  ⟨103, [0], 1, some 4⟩,
  ⟨101, [0], 1, some 5⟩,
  ⟨104, [0], 1, some 0⟩,
  ⟨103, [0], 1, some 1⟩,
  ⟨104, [0], 1, some 2⟩,
  ⟨104, [0], 1, some 3⟩,
  ⟨104, [0], 1, some 4⟩,
  ⟨103, [0], 1, some 5⟩,
  ⟨105, [0], 1, some 0⟩,
  ⟨105, [0], 1, some 1⟩,
  ⟨103, [0], 1, some 2⟩,
  ⟨103, [0], 1, some 3⟩,
  ⟨105, [0], 1, some 4⟩,
  ⟨105, [0], 1, some 5⟩,
  ⟨107, [0], 1, some 0⟩,
  ⟨107, [0], 1, some 4⟩,
  ⟨107, [0], 1, some 1⟩,
  ⟨107, [0], 1, some 5⟩,
  ⟨107, [0], 1, some 2⟩,
  ⟨107, [0], 1, some 3⟩,
  ⟨123, [32], 1, some 0⟩,
  ⟨123, [32], 1, some 1⟩,
  ⟨123, [32], 1, some 2⟩,
  ⟨123, [32], 1, some 3⟩,
  ⟨123, [32], 1, some 4⟩,
  ⟨123, [32], 1, some 5⟩,
  ⟨131, [32], 1, some 0⟩,
  ⟨131, [32], 1, some 1⟩
]
private def as_n2_1 : List ModAddrSpec := [
  ⟨131, [32], 1, some 2⟩,
  ⟨131, [32], 1, some 3⟩,
  ⟨131, [32], 1, some 4⟩,
  ⟨131, [32], 1, some 5⟩,
  ⟨141, [32], 1, some 0⟩,
  ⟨141, [32], 1, some 1⟩,
  ⟨141, [32], 1, some 2⟩,
  ⟨141, [32], 1, some 3⟩,
  ⟨141, [32], 1, some 4⟩,
  ⟨141, [32], 1, some 5⟩,
  ⟨152, [32], 1, some 0⟩,
  ⟨152, [32], 1, some 1⟩,
  ⟨152, [32], 1, some 2⟩,
  ⟨152, [32], 1, some 3⟩,
  ⟨152, [32], 1, some 4⟩,
  ⟨152, [32], 1, some 5⟩,
  ⟨161, [32], 1, some 0⟩,
  ⟨161, [32], 1, some 1⟩,
  ⟨161, [32], 1, some 2⟩,
  ⟨161, [32], 1, some 3⟩,
  ⟨161, [32], 1, some 4⟩,
  ⟨161, [32], 1, some 5⟩,
  ⟨166, [32], 1, some 0⟩,
  ⟨166, [32], 1, some 1⟩,
  ⟨166, [32], 1, some 2⟩,
  ⟨166, [32], 1, some 3⟩,
  ⟨166, [32], 1, some 4⟩,
  ⟨166, [32], 1, some 5⟩,
  ⟨171, [32], 1, some 0⟩,
  ⟨171, [32], 1, some 1⟩,
  ⟨171, [32], 1, some 2⟩,
  ⟨171, [32], 1, some 3⟩,
  ⟨171, [32], 1, some 4⟩,
  ⟨171, [32], 1, some 5⟩,
  ⟨176, [32], 1, some 0⟩,
  ⟨176, [32], 1, some 1⟩,
  ⟨176, [32], 1, some 2⟩,
  ⟨176, [32], 1, some 3⟩,
  ⟨176, [32], 1, some 4⟩,
  ⟨176, [32], 1, some 5⟩,
  ⟨181, [32], 1, some 0⟩,
  ⟨181, [32], 1, some 1⟩,
  ⟨181, [32], 1, some 2⟩,
  ⟨181, [32], 1, some 3⟩,
  ⟨181, [32], 1, some 4⟩,
  ⟨181, [32], 1, some 5⟩,
  ⟨186, [32], 1, some 0⟩,
  ⟨186, [32], 1, some 1⟩,
  ⟨186, [32], 1, some 2⟩,
  ⟨186, [32], 1, some 3⟩,
  ⟨186, [32], 1, some 4⟩,
  ⟨186, [32], 1, some 5⟩,
  ⟨191, [32], 1, some 0⟩,
  ⟨191, [32], 1, some 1⟩,
  ⟨191, [32], 1, some 2⟩,
  ⟨191, [32], 1, some 3⟩,
  ⟨191, [32], 1, some 4⟩,
  ⟨191, [32], 1, some 5⟩,
  ⟨200, [32], 1, some 0⟩,
  ⟨200, [32], 1, some 1⟩,
  ⟨200, [32], 1, some 2⟩,
  ⟨200, [32], 1, some 3⟩,
  ⟨200, [32], 1, some 4⟩,
  ⟨200, [32], 1, some 5⟩,
  ⟨207, [32], 1, some 0⟩,
  ⟨207, [32], 1, some 1⟩,
  ⟨207, [32], 1, some 2⟩,
  ⟨207, [32], 1, some 3⟩,
  ⟨207, [32], 1, some 4⟩,
  ⟨207, [32], 1, some 5⟩,
  ⟨212, [32], 1, some 0⟩,
  ⟨212, [32], 1, some 1⟩,
  ⟨212, [32], 1, some 2⟩,
  ⟨212, [32], 1, some 3⟩,
  ⟨212, [32], 1, some 4⟩,
  ⟨212, [32], 1, some 5⟩,
  ⟨217, [32], 1, some 0⟩,
  ⟨217, [32], 1, some 1⟩,
  ⟨217, [32], 1, some 2⟩,
  ⟨217, [32], 1, some 3⟩,
  ⟨217, [32], 1, some 4⟩,
  ⟨217, [32], 1, some 5⟩,
  ⟨222, [32], 1, some 0⟩,
  ⟨222, [32], 1, some 1⟩,
  ⟨222, [32], 1, some 2⟩,
  ⟨222, [32], 1, some 3⟩,
  ⟨222, [32], 1, some 4⟩,
  ⟨222, [32], 1, some 5⟩,
  ⟨227, [32], 1, some 0⟩,
  ⟨227, [32], 1, some 1⟩,
  ⟨227, [32], 1, some 2⟩,
  ⟨227, [32], 1, some 3⟩,
  ⟨227, [32], 1, some 4⟩,
  ⟨227, [32], 1, some 5⟩,
  ⟨232, [32], 1, some 0⟩,
  ⟨232, [32], 1, some 1⟩,
  ⟨232, [32], 1, some 2⟩,
  ⟨232, [32], 1, some 3⟩,
  ⟨232, [32], 1, some 4⟩,
  ⟨232, [32], 1, some 5⟩,
  ⟨237, [32], 1, some 0⟩,
  ⟨237, [32], 1, some 1⟩,
  ⟨237, [32], 1, some 2⟩,
  ⟨237, [32], 1, some 3⟩,
  ⟨237, [32], 1, some 4⟩,
  ⟨237, [32], 1, some 5⟩,
  ⟨246, [32], 1, some 0⟩,
  ⟨246, [32], 1, some 1⟩,
  ⟨246, [32], 1, some 2⟩,
  ⟨246, [32], 1, some 3⟩,
  ⟨246, [32], 1, some 4⟩,
  ⟨246, [32], 1, some 5⟩,
  ⟨253, [32], 1, some 0⟩,
  ⟨253, [32], 1, some 1⟩,
  ⟨253, [32], 1, some 2⟩,
  ⟨253, [32], 1, some 3⟩,
  ⟨253, [32], 1, some 4⟩,
  ⟨253, [32], 1, some 5⟩,
  ⟨258, [32], 1, some 0⟩,
  ⟨258, [32], 1, some 1⟩,
  ⟨258, [32], 1, some 2⟩,
  ⟨258, [32], 1, some 3⟩,
  ⟨258, [32], 1, some 4⟩,
  ⟨258, [32], 1, some 5⟩,
  ⟨263, [32], 1, some 0⟩,
  ⟨263, [32], 1, some 1⟩,
  ⟨263, [32], 1, some 2⟩,
  ⟨263, [32], 1, some 3⟩
]
private def as_n2_2 : List ModAddrSpec := [
  ⟨263, [32], 1, some 4⟩,
  ⟨263, [32], 1, some 5⟩,
  ⟨268, [32], 1, some 0⟩,
  ⟨268, [32], 1, some 1⟩,
  ⟨268, [32], 1, some 2⟩,
  ⟨268, [32], 1, some 3⟩,
  ⟨268, [32], 1, some 4⟩,
  ⟨268, [32], 1, some 5⟩,
  ⟨273, [32], 1, some 0⟩,
  ⟨273, [32], 1, some 1⟩,
  ⟨273, [32], 1, some 2⟩,
  ⟨273, [32], 1, some 3⟩,
  ⟨273, [32], 1, some 4⟩,
  ⟨273, [32], 1, some 5⟩,
  ⟨278, [32], 1, some 0⟩,
  ⟨278, [32], 1, some 1⟩,
  ⟨278, [32], 1, some 2⟩,
  ⟨278, [32], 1, some 3⟩,
  ⟨278, [32], 1, some 4⟩,
  ⟨278, [32], 1, some 5⟩,
  ⟨283, [32], 1, some 0⟩,
  ⟨283, [32], 1, some 1⟩,
  ⟨283, [32], 1, some 2⟩,
  ⟨283, [32], 1, some 3⟩,
  ⟨283, [32], 1, some 4⟩,
  ⟨283, [32], 1, some 5⟩,
  ⟨292, [32], 1, some 0⟩,
  ⟨292, [32], 1, some 1⟩,
  ⟨292, [32], 1, some 2⟩,
  ⟨292, [32], 1, some 3⟩,
  ⟨292, [32], 1, some 4⟩,
  ⟨292, [32], 1, some 5⟩,
  ⟨299, [32], 1, some 0⟩,
  ⟨299, [32], 1, some 1⟩,
  ⟨299, [32], 1, some 2⟩,
  ⟨299, [32], 1, some 3⟩,
  ⟨299, [32], 1, some 4⟩,
  ⟨299, [32], 1, some 5⟩,
  ⟨304, [32], 1, some 0⟩,
  ⟨304, [32], 1, some 1⟩,
  ⟨304, [32], 1, some 2⟩,
  ⟨304, [32], 1, some 3⟩,
  ⟨304, [32], 1, some 4⟩,
  ⟨304, [32], 1, some 5⟩,
  ⟨309, [32], 1, some 0⟩,
  ⟨309, [32], 1, some 1⟩,
  ⟨309, [32], 1, some 2⟩,
  ⟨309, [32], 1, some 3⟩,
  ⟨309, [32], 1, some 4⟩,
  ⟨309, [32], 1, some 5⟩,
  ⟨314, [32], 1, some 0⟩,
  ⟨314, [32], 1, some 1⟩,
  ⟨314, [32], 1, some 2⟩,
  ⟨314, [32], 1, some 3⟩,
  ⟨314, [32], 1, some 4⟩,
  ⟨314, [32], 1, some 5⟩,
  ⟨319, [32], 1, some 0⟩,
  ⟨319, [32], 1, some 1⟩,
  ⟨319, [32], 1, some 2⟩,
  ⟨319, [32], 1, some 3⟩,
  ⟨319, [32], 1, some 4⟩,
  ⟨319, [32], 1, some 5⟩,
  ⟨324, [32], 1, some 0⟩,
  ⟨324, [32], 1, some 1⟩,
  ⟨324, [32], 1, some 2⟩,
  ⟨324, [32], 1, some 3⟩,
  ⟨324, [32], 1, some 4⟩,
  ⟨324, [32], 1, some 5⟩,
  ⟨329, [32], 1, some 0⟩,
  ⟨329, [32], 1, some 1⟩,
  ⟨329, [32], 1, some 2⟩,
  ⟨329, [32], 1, some 3⟩,
  ⟨329, [32], 1, some 4⟩,
  ⟨329, [32], 1, some 5⟩,
  ⟨345, tids_0, 1, some 10⟩,
  ⟨333, tids_0, 1, some 11⟩,
  ⟨345, tids_0, 1, some 12⟩,
  ⟨333, tids_0, 1, some 13⟩,
  ⟨345, tids_0, 1, some 14⟩,
  ⟨333, tids_0, 1, some 15⟩,
  ⟨345, tids_0, 1, some 16⟩,
  ⟨333, tids_0, 1, some 17⟩,
  ⟨345, tids_0, 1, some 18⟩,
  ⟨333, tids_0, 1, some 19⟩,
  ⟨345, tids_0, 1, some 20⟩,
  ⟨333, tids_0, 1, some 21⟩,
  ⟨350, tids_0, 1, some 10⟩,
  ⟨350, tids_0, 1, some 12⟩,
  ⟨350, tids_0, 1, some 14⟩,
  ⟨350, tids_0, 1, some 16⟩,
  ⟨350, tids_0, 1, some 18⟩,
  ⟨350, tids_0, 1, some 20⟩,
  ⟨354, tids_0, 1, some 10⟩,
  ⟨354, tids_0, 1, some 12⟩,
  ⟨354, tids_0, 1, some 14⟩,
  ⟨354, tids_0, 1, some 16⟩,
  ⟨354, tids_0, 1, some 18⟩,
  ⟨354, tids_0, 1, some 20⟩,
  ⟨358, tids_0, 1, some 10⟩,
  ⟨358, tids_0, 1, some 12⟩,
  ⟨358, tids_0, 1, some 14⟩,
  ⟨358, tids_0, 1, some 16⟩,
  ⟨358, tids_0, 1, some 18⟩,
  ⟨358, tids_0, 1, some 20⟩,
  ⟨363, tids_0, 1, some 10⟩,
  ⟨363, tids_0, 1, some 12⟩,
  ⟨363, tids_0, 1, some 14⟩,
  ⟨363, tids_0, 1, some 16⟩,
  ⟨363, tids_0, 1, some 18⟩,
  ⟨363, tids_0, 1, some 20⟩,
  ⟨368, tids_0, 1, some 10⟩,
  ⟨368, tids_0, 1, some 12⟩,
  ⟨368, tids_0, 1, some 14⟩,
  ⟨368, tids_0, 1, some 16⟩,
  ⟨368, tids_0, 1, some 18⟩,
  ⟨368, tids_0, 1, some 20⟩,
  ⟨372, tids_0, 1, some 10⟩,
  ⟨372, tids_0, 1, some 12⟩,
  ⟨372, tids_0, 1, some 14⟩,
  ⟨372, tids_0, 1, some 16⟩,
  ⟨372, tids_0, 1, some 18⟩,
  ⟨372, tids_0, 1, some 20⟩,
  ⟨376, tids_0, 1, some 10⟩,
  ⟨376, tids_0, 1, some 12⟩,
  ⟨376, tids_0, 1, some 14⟩,
  ⟨376, tids_0, 1, some 16⟩,
  ⟨376, tids_0, 1, some 18⟩,
  ⟨376, tids_0, 1, some 20⟩
]
private def as_n2_3 : List ModAddrSpec := [
  ⟨380, tids_0, 1, some 10⟩,
  ⟨380, tids_0, 1, some 12⟩,
  ⟨380, tids_0, 1, some 14⟩,
  ⟨380, tids_0, 1, some 16⟩,
  ⟨380, tids_0, 1, some 18⟩,
  ⟨380, tids_0, 1, some 20⟩,
  ⟨384, tids_0, 1, some 10⟩,
  ⟨384, tids_0, 1, some 12⟩,
  ⟨384, tids_0, 1, some 14⟩,
  ⟨384, tids_0, 1, some 16⟩,
  ⟨384, tids_0, 1, some 18⟩,
  ⟨384, tids_0, 1, some 20⟩,
  ⟨388, tids_0, 1, some 10⟩,
  ⟨388, tids_0, 1, some 12⟩,
  ⟨388, tids_0, 1, some 14⟩,
  ⟨388, tids_0, 1, some 16⟩,
  ⟨388, tids_0, 1, some 18⟩,
  ⟨388, tids_0, 1, some 20⟩,
  ⟨392, tids_0, 1, some 10⟩,
  ⟨392, tids_0, 1, some 12⟩,
  ⟨392, tids_0, 1, some 14⟩,
  ⟨392, tids_0, 1, some 16⟩,
  ⟨392, tids_0, 1, some 18⟩,
  ⟨392, tids_0, 1, some 20⟩,
  ⟨396, tids_0, 1, some 10⟩,
  ⟨396, tids_0, 1, some 12⟩,
  ⟨396, tids_0, 1, some 14⟩,
  ⟨396, tids_0, 1, some 16⟩,
  ⟨396, tids_0, 1, some 18⟩,
  ⟨396, tids_0, 1, some 20⟩,
  ⟨400, tids_0, 1, some 10⟩,
  ⟨400, tids_0, 1, some 12⟩,
  ⟨400, tids_0, 1, some 14⟩,
  ⟨400, tids_0, 1, some 16⟩,
  ⟨400, tids_0, 1, some 18⟩,
  ⟨400, tids_0, 1, some 20⟩,
  ⟨403, tids_0, 1, some 10⟩,
  ⟨403, tids_0, 1, some 12⟩,
  ⟨403, tids_0, 1, some 14⟩,
  ⟨403, tids_0, 1, some 16⟩,
  ⟨403, tids_0, 1, some 18⟩,
  ⟨403, tids_0, 1, some 20⟩,
  ⟨413, tids_1, 1, none⟩,
  ⟨430, tids_1, 1, some 22⟩,
  ⟨430, tids_1, 1, some 23⟩,
  ⟨436, tids_1, 1, some 22⟩,
  ⟨436, tids_1, 1, some 23⟩,
  ⟨442, tids_1, 1, some 22⟩,
  ⟨442, tids_1, 1, some 23⟩,
  ⟨448, tids_1, 1, some 22⟩,
  ⟨448, tids_1, 1, some 23⟩,
  ⟨454, tids_1, 1, some 22⟩,
  ⟨454, tids_1, 1, some 23⟩,
  ⟨460, tids_1, 1, some 22⟩,
  ⟨460, tids_1, 1, some 23⟩,
  ⟨466, tids_1, 1, some 22⟩,
  ⟨466, tids_1, 1, some 23⟩,
  ⟨472, tids_1, 1, some 22⟩,
  ⟨472, tids_1, 1, some 23⟩,
  ⟨20, [128], 1, none⟩,
  ⟨478, tids_1, 1, some 22⟩,
  ⟨478, tids_1, 1, some 23⟩,
  ⟨481, tids_1, 1, some 22⟩,
  ⟨481, tids_1, 1, some 23⟩,
  ⟨484, tids_1, 1, some 22⟩,
  ⟨484, tids_1, 1, some 23⟩,
  ⟨487, tids_1, 1, some 22⟩,
  ⟨487, tids_1, 1, some 23⟩,
  ⟨490, tids_1, 1, some 22⟩,
  ⟨490, tids_1, 1, some 23⟩,
  ⟨493, tids_1, 1, some 22⟩,
  ⟨493, tids_1, 1, some 23⟩,
  ⟨496, tids_1, 1, some 22⟩,
  ⟨496, tids_1, 1, some 23⟩,
  ⟨499, tids_1, 1, some 22⟩,
  ⟨499, tids_1, 1, some 23⟩,
  ⟨475, [128], 1, none⟩,
  ⟨413, tids_2, 1, none⟩,
  ⟨430, tids_2, 1, some 22⟩,
  ⟨430, tids_2, 1, some 23⟩,
  ⟨436, tids_2, 1, some 22⟩,
  ⟨436, tids_2, 1, some 23⟩,
  ⟨442, tids_2, 1, some 22⟩,
  ⟨442, tids_2, 1, some 23⟩,
  ⟨448, tids_2, 1, some 22⟩,
  ⟨448, tids_2, 1, some 23⟩,
  ⟨454, tids_2, 1, some 22⟩,
  ⟨454, tids_2, 1, some 23⟩,
  ⟨460, tids_2, 1, some 22⟩,
  ⟨460, tids_2, 1, some 23⟩,
  ⟨466, tids_2, 1, some 22⟩,
  ⟨466, tids_2, 1, some 23⟩,
  ⟨472, tids_2, 1, some 22⟩,
  ⟨472, tids_2, 1, some 23⟩,
  ⟨478, tids_2, 1, some 22⟩,
  ⟨478, tids_2, 1, some 23⟩,
  ⟨481, tids_2, 1, some 22⟩,
  ⟨481, tids_2, 1, some 23⟩,
  ⟨484, tids_2, 1, some 22⟩,
  ⟨484, tids_2, 1, some 23⟩,
  ⟨487, tids_2, 1, some 22⟩,
  ⟨487, tids_2, 1, some 23⟩,
  ⟨490, tids_2, 1, some 22⟩,
  ⟨490, tids_2, 1, some 23⟩,
  ⟨493, tids_2, 1, some 22⟩,
  ⟨493, tids_2, 1, some 23⟩,
  ⟨496, tids_2, 1, some 22⟩,
  ⟨496, tids_2, 1, some 23⟩,
  ⟨499, tids_2, 1, some 22⟩,
  ⟨499, tids_2, 1, some 23⟩
]
private def ai_n2_0 : List AccessInfo2D := [
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 0, 0, 4, 0], #[(180224, 180736), (0, 0), (0, 0), (0, 0), (180224, 180736), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 7, 0, 0, 0, 11], #[(0, 0), (180736, 181248), (0, 0), (0, 0), (0, 0), (180736, 181248)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 14, 15, 0, 0], #[(0, 0), (0, 0), (181248, 181760), (181248, 181760), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[18, 0, 0, 0, 19, 0], #[(181760, 182784), (0, 0), (0, 0), (0, 0), (181760, 182784), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 20, 0, 0, 0, 21], #[(0, 0), (182784, 183808), (0, 0), (0, 0), (0, 0), (182784, 183808)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 22, 23, 0, 0], #[(0, 0), (0, 0), (183808, 184832), (183808, 184832), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[24, 0, 0, 0, 28, 0], #[(32768, 49152), (0, 0), (0, 0), (0, 0), (32768, 49152), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 31, 0, 0, 0, 35], #[(0, 0), (49152, 65536), (0, 0), (0, 0), (0, 0), (49152, 65536)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 38, 39, 0, 0], #[(0, 0), (0, 0), (65536, 81920), (65536, 81920), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[42, 0, 0, 0, 43, 0], #[(81920, 114688), (0, 0), (0, 0), (0, 0), (81920, 114688), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 44, 0, 0, 0, 45], #[(0, 0), (114688, 147456), (0, 0), (0, 0), (0, 0), (114688, 147456)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 46, 47, 0, 0], #[(0, 0), (0, 0), (147456, 180224), (147456, 180224), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 50, 51, 0, 0], #[(0, 0), (0, 0), (32768, 49152), (32768, 49152), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[54, 0, 0, 0, 58, 0], #[(49152, 65536), (0, 0), (0, 0), (0, 0), (49152, 65536), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 61, 0, 0, 0, 65], #[(0, 0), (65536, 81920), (0, 0), (0, 0), (0, 0), (65536, 81920)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 66, 67, 0, 0], #[(0, 0), (0, 0), (81920, 114688), (81920, 114688), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[68, 0, 0, 0, 69, 0], #[(114688, 147456), (0, 0), (0, 0), (0, 0), (114688, 147456), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 70, 0, 0, 0, 71], #[(0, 0), (147456, 180224), (0, 0), (0, 0), (0, 0), (147456, 180224)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 73, 0, 0, 0, 77], #[(0, 0), (32768, 49152), (0, 0), (0, 0), (0, 0), (32768, 49152)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 80, 81, 0, 0], #[(0, 0), (0, 0), (49152, 65536), (49152, 65536), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[84, 0, 0, 0, 88, 0], #[(65536, 81920), (0, 0), (0, 0), (0, 0), (65536, 81920), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 90, 0, 0, 0, 91], #[(0, 0), (81920, 114688), (0, 0), (0, 0), (0, 0), (81920, 114688)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 92, 93, 0, 0], #[(0, 0), (0, 0), (114688, 147456), (114688, 147456), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[94, 0, 0, 0, 95, 0], #[(147456, 180224), (0, 0), (0, 0), (0, 0), (147456, 180224), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[96, 0, 0, 0, 100, 0], #[(32768, 49152), (0, 0), (0, 0), (0, 0), (32768, 49152), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 103, 0, 0, 0, 107], #[(0, 0), (49152, 65536), (0, 0), (0, 0), (0, 0), (49152, 65536)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 110, 111, 0, 0], #[(0, 0), (0, 0), (65536, 81920), (65536, 81920), (0, 0), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[114, 0, 0, 0, 115, 0], #[(81920, 114688), (0, 0), (0, 0), (0, 0), (81920, 114688), (0, 0)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 116, 0, 0, 0, 117], #[(0, 0), (114688, 147456), (0, 0), (0, 0), (0, 0), (114688, 147456)], false⟩,
  ⟨0, 0, true, 2, 0, 2, true, 8, 3, none, #[0, 0, 118, 119, 0, 0], #[(0, 0), (0, 0), (147456, 180224), (147456, 180224), (0, 0), (0, 0)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[120, 121, 122, 123, 124, 125], #[(180224, 180736), (180736, 181248), (181248, 181760), (181248, 181760), (180224, 180736), (180736, 181248)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[126, 127, 128, 129, 130, 131], #[(181760, 182272), (182784, 183296), (183808, 184320), (183808, 184320), (181760, 182272), (182784, 183296)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[132, 133, 134, 135, 136, 137], #[(182272, 182784), (183296, 183808), (184320, 184832), (184320, 184832), (182272, 182784), (183296, 183808)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[138, 139, 140, 141, 142, 143], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[144, 145, 146, 147, 148, 149], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[150, 151, 152, 153, 154, 155], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[156, 157, 158, 159, 160, 161], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[162, 163, 164, 165, 166, 167], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[168, 169, 170, 171, 172, 173], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[174, 175, 176, 177, 178, 179], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[180, 181, 182, 183, 184, 185], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[186, 187, 188, 189, 190, 191], #[(49152, 65536), (65536, 81920), (32768, 49152), (32768, 49152), (49152, 65536), (65536, 81920)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[192, 193, 194, 195, 196, 197], #[(114688, 147456), (147456, 180224), (81920, 114688), (81920, 114688), (114688, 147456), (147456, 180224)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[198, 199, 200, 201, 202, 203], #[(49152, 65536), (65536, 81920), (32768, 49152), (32768, 49152), (49152, 65536), (65536, 81920)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[204, 205, 206, 207, 208, 209], #[(114688, 147456), (147456, 180224), (81920, 114688), (81920, 114688), (114688, 147456), (147456, 180224)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[210, 211, 212, 213, 214, 215], #[(49152, 65536), (65536, 81920), (32768, 49152), (32768, 49152), (49152, 65536), (65536, 81920)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[216, 217, 218, 219, 220, 221], #[(114688, 147456), (147456, 180224), (81920, 114688), (81920, 114688), (114688, 147456), (147456, 180224)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[222, 223, 224, 225, 226, 227], #[(49152, 65536), (65536, 81920), (32768, 49152), (32768, 49152), (49152, 65536), (65536, 81920)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[228, 229, 230, 231, 232, 233], #[(114688, 147456), (147456, 180224), (81920, 114688), (81920, 114688), (114688, 147456), (147456, 180224)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[234, 235, 236, 237, 238, 239], #[(65536, 81920), (32768, 49152), (49152, 65536), (49152, 65536), (65536, 81920), (32768, 49152)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[240, 241, 242, 243, 244, 245], #[(147456, 180224), (81920, 114688), (114688, 147456), (114688, 147456), (147456, 180224), (81920, 114688)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[246, 247, 248, 249, 250, 251], #[(65536, 81920), (32768, 49152), (49152, 65536), (49152, 65536), (65536, 81920), (32768, 49152)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[252, 253, 254, 255, 256, 257], #[(147456, 180224), (81920, 114688), (114688, 147456), (114688, 147456), (147456, 180224), (81920, 114688)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[258, 259, 260, 261, 262, 263], #[(65536, 81920), (32768, 49152), (49152, 65536), (49152, 65536), (65536, 81920), (32768, 49152)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[264, 265, 266, 267, 268, 269], #[(147456, 180224), (81920, 114688), (114688, 147456), (114688, 147456), (147456, 180224), (81920, 114688)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[270, 271, 272, 273, 274, 275], #[(65536, 81920), (32768, 49152), (49152, 65536), (49152, 65536), (65536, 81920), (32768, 49152)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[276, 277, 278, 279, 280, 281], #[(147456, 180224), (81920, 114688), (114688, 147456), (114688, 147456), (147456, 180224), (81920, 114688)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[282, 283, 284, 285, 286, 287], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[288, 289, 290, 291, 292, 293], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[294, 295, 296, 297, 298, 299], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[300, 301, 302, 303, 304, 305], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[306, 307, 308, 309, 310, 311], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[312, 313, 314, 315, 316, 317], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[318, 319, 320, 321, 322, 323], #[(32768, 49152), (49152, 65536), (65536, 81920), (65536, 81920), (32768, 49152), (49152, 65536)], false⟩
]
private def ai_n2_1 : List AccessInfo2D := [
  ⟨1, 2, true, 2, 0, 2, true, 8, 3, none, #[324, 325, 326, 327, 328, 329], #[(81920, 114688), (114688, 147456), (147456, 180224), (147456, 180224), (81920, 114688), (114688, 147456)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[330, 0, 332, 0, 334, 0, 336, 0, 338, 0, 340, 0], #[(180224, 180352), (0, 0), (180736, 180864), (0, 0), (181248, 181376), (0, 0), (181248, 181376), (0, 0), (180224, 180352), (0, 0), (180736, 180864), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[342, 0, 343, 0, 344, 0, 345, 0, 346, 0, 347, 0], #[(180352, 180480), (0, 0), (180864, 180992), (0, 0), (181376, 181504), (0, 0), (181376, 181504), (0, 0), (180352, 180480), (0, 0), (180864, 180992), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[348, 0, 349, 0, 350, 0, 351, 0, 352, 0, 353, 0], #[(180480, 180608), (0, 0), (180992, 181120), (0, 0), (181504, 181632), (0, 0), (181504, 181632), (0, 0), (180480, 180608), (0, 0), (180992, 181120), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[354, 0, 355, 0, 356, 0, 357, 0, 358, 0, 359, 0], #[(180608, 180736), (0, 0), (181120, 181248), (0, 0), (181632, 181760), (0, 0), (181632, 181760), (0, 0), (180608, 180736), (0, 0), (181120, 181248), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[360, 0, 361, 0, 362, 0, 363, 0, 364, 0, 365, 0], #[(180224, 180736), (0, 0), (180736, 181248), (0, 0), (181248, 181760), (0, 0), (181248, 181760), (0, 0), (180224, 180736), (0, 0), (180736, 181248), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[366, 0, 367, 0, 368, 0, 369, 0, 370, 0, 371, 0], #[(181760, 181888), (0, 0), (182784, 182912), (0, 0), (183808, 183936), (0, 0), (183808, 183936), (0, 0), (181760, 181888), (0, 0), (182784, 182912), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[372, 0, 373, 0, 374, 0, 375, 0, 376, 0, 377, 0], #[(181888, 182016), (0, 0), (182912, 183040), (0, 0), (183936, 184064), (0, 0), (183936, 184064), (0, 0), (181888, 182016), (0, 0), (182912, 183040), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[378, 0, 379, 0, 380, 0, 381, 0, 382, 0, 383, 0], #[(182016, 182144), (0, 0), (183040, 183168), (0, 0), (184064, 184192), (0, 0), (184064, 184192), (0, 0), (182016, 182144), (0, 0), (183040, 183168), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[384, 0, 385, 0, 386, 0, 387, 0, 388, 0, 389, 0], #[(182144, 182272), (0, 0), (183168, 183296), (0, 0), (184192, 184320), (0, 0), (184192, 184320), (0, 0), (182144, 182272), (0, 0), (183168, 183296), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[390, 0, 391, 0, 392, 0, 393, 0, 394, 0, 395, 0], #[(181760, 182272), (0, 0), (182784, 183296), (0, 0), (183808, 184320), (0, 0), (183808, 184320), (0, 0), (181760, 182272), (0, 0), (182784, 183296), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[396, 0, 397, 0, 398, 0, 399, 0, 400, 0, 401, 0], #[(182272, 182400), (0, 0), (183296, 183424), (0, 0), (184320, 184448), (0, 0), (184320, 184448), (0, 0), (182272, 182400), (0, 0), (183296, 183424), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[402, 0, 403, 0, 404, 0, 405, 0, 406, 0, 407, 0], #[(182400, 182528), (0, 0), (183424, 183552), (0, 0), (184448, 184576), (0, 0), (184448, 184576), (0, 0), (182400, 182528), (0, 0), (183424, 183552), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[408, 0, 409, 0, 410, 0, 411, 0, 412, 0, 413, 0], #[(182528, 182656), (0, 0), (183552, 183680), (0, 0), (184576, 184704), (0, 0), (184576, 184704), (0, 0), (182528, 182656), (0, 0), (183552, 183680), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[414, 0, 415, 0, 416, 0, 417, 0, 418, 0, 419, 0], #[(182656, 182784), (0, 0), (183680, 183808), (0, 0), (184704, 184832), (0, 0), (184704, 184832), (0, 0), (182656, 182784), (0, 0), (183680, 183808), (0, 0)], false⟩,
  ⟨2, 4, true, 2, 0, 2, true, 16, 6, none, #[420, 0, 421, 0, 422, 0, 423, 0, 424, 0, 425, 0], #[(182272, 182784), (0, 0), (183296, 183808), (0, 0), (184320, 184832), (0, 0), (184320, 184832), (0, 0), (182272, 182784), (0, 0), (183296, 183808), (0, 0)], false⟩,
  ⟨3, 6, false, 1, 0, 0, false, 0, 1, none, #[426], #[(184952, 184956)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[427, 428], #[(112, 3984), (0, 4096)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[429, 430], #[(96, 4000), (16, 4080)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[431, 432], #[(80, 4016), (32, 4064)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[433, 434], #[(64, 4032), (48, 4048)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[435, 436], #[(48, 4048), (64, 4032)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[437, 438], #[(32, 4064), (80, 4016)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[439, 440], #[(16, 4080), (96, 4000)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[441, 442], #[(0, 4096), (112, 3984)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[443, 443], #[(0, 16384), (0, 16384)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[444, 445], #[(16496, 20368), (16384, 20480)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[446, 447], #[(16480, 20384), (16400, 20464)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[448, 449], #[(16464, 20400), (16416, 20448)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[450, 451], #[(16448, 20416), (16432, 20432)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[452, 453], #[(16432, 20432), (16448, 20416)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[454, 455], #[(16416, 20448), (16464, 20400)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[456, 457], #[(16400, 20464), (16480, 20384)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[458, 459], #[(16384, 20480), (16496, 20368)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[460, 460], #[(16384, 32768), (16384, 32768)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[427, 428], #[(112, 3984), (0, 4096)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[429, 430], #[(96, 4000), (16, 4080)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[431, 432], #[(80, 4016), (32, 4064)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[433, 434], #[(64, 4032), (48, 4048)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[435, 436], #[(48, 4048), (64, 4032)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[437, 438], #[(32, 4064), (80, 4016)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[439, 440], #[(16, 4080), (96, 4000)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[441, 442], #[(0, 4096), (112, 3984)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[443, 443], #[(0, 16384), (0, 16384)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[444, 445], #[(16496, 20368), (16384, 20480)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[446, 447], #[(16480, 20384), (16400, 20464)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[448, 449], #[(16464, 20400), (16416, 20448)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[450, 451], #[(16448, 20416), (16432, 20432)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[452, 453], #[(16432, 20432), (16448, 20416)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[454, 455], #[(16416, 20448), (16464, 20400)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[456, 457], #[(16400, 20464), (16480, 20384)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[458, 459], #[(16384, 20480), (16496, 20368)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[460, 460], #[(16384, 32768), (16384, 32768)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[427, 428], #[(112, 3984), (0, 4096)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[429, 430], #[(96, 4000), (16, 4080)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[431, 432], #[(80, 4016), (32, 4064)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[433, 434], #[(64, 4032), (48, 4048)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[435, 436], #[(48, 4048), (64, 4032)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[437, 438], #[(32, 4064), (80, 4016)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[439, 440], #[(16, 4080), (96, 4000)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[441, 442], #[(0, 4096), (112, 3984)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[443, 443], #[(0, 16384), (0, 16384)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[444, 445], #[(16496, 20368), (16384, 20480)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[446, 447], #[(16480, 20384), (16400, 20464)], true⟩
]
private def ai_n2_2 : List AccessInfo2D := [
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[448, 449], #[(16464, 20400), (16416, 20448)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[450, 451], #[(16448, 20416), (16432, 20432)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[452, 453], #[(16432, 20432), (16448, 20416)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[454, 455], #[(16416, 20448), (16464, 20400)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[456, 457], #[(16400, 20464), (16480, 20384)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[458, 459], #[(16384, 20480), (16496, 20368)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[460, 460], #[(16384, 32768), (16384, 32768)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[427, 428], #[(112, 3984), (0, 4096)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[429, 430], #[(96, 4000), (16, 4080)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[431, 432], #[(80, 4016), (32, 4064)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[433, 434], #[(64, 4032), (48, 4048)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[435, 436], #[(48, 4048), (64, 4032)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[437, 438], #[(32, 4064), (80, 4016)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[439, 440], #[(16, 4080), (96, 4000)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[441, 442], #[(0, 4096), (112, 3984)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[443, 443], #[(0, 16384), (0, 16384)], false⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[444, 445], #[(16496, 20368), (16384, 20480)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[446, 447], #[(16480, 20384), (16400, 20464)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[448, 449], #[(16464, 20400), (16416, 20448)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[450, 451], #[(16448, 20416), (16432, 20432)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[452, 453], #[(16432, 20432), (16448, 20416)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[454, 455], #[(16416, 20448), (16464, 20400)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[456, 457], #[(16400, 20464), (16480, 20384)], true⟩,
  ⟨4, 6, true, 2, 0, 2, false, 0, 1, none, #[458, 459], #[(16384, 20480), (16496, 20368)], true⟩,
  ⟨5, 6, true, 2, 0, 2, false, 0, 1, none, #[460, 460], #[(16384, 32768), (16384, 32768)], false⟩,
  ⟨6, 7, false, 1, 0, 0, false, 0, 1, none, #[461], #[(184952, 184956)], false⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[462, 463], #[(4208, 16272), (4096, 16384)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[464, 465], #[(4192, 16288), (4112, 16368)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[466, 467], #[(4176, 16304), (4128, 16352)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[468, 469], #[(4160, 16320), (4144, 16336)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[470, 471], #[(4144, 16336), (4160, 16320)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[472, 473], #[(4128, 16352), (4176, 16304)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[474, 475], #[(4112, 16368), (4192, 16288)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[476, 477], #[(4096, 16384), (4208, 16272)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[478, 479], #[(20592, 32656), (20480, 32768)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[480, 481], #[(20576, 32672), (20496, 32752)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[482, 483], #[(20560, 32688), (20512, 32736)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[484, 485], #[(20544, 32704), (20528, 32720)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[486, 487], #[(20528, 32720), (20544, 32704)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[488, 489], #[(20512, 32736), (20560, 32688)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[490, 491], #[(20496, 32752), (20576, 32672)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[492, 493], #[(20480, 32768), (20592, 32656)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[462, 463], #[(4208, 16272), (4096, 16384)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[464, 465], #[(4192, 16288), (4112, 16368)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[466, 467], #[(4176, 16304), (4128, 16352)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[468, 469], #[(4160, 16320), (4144, 16336)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[470, 471], #[(4144, 16336), (4160, 16320)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[472, 473], #[(4128, 16352), (4176, 16304)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[474, 475], #[(4112, 16368), (4192, 16288)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[476, 477], #[(4096, 16384), (4208, 16272)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[478, 479], #[(20592, 32656), (20480, 32768)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[480, 481], #[(20576, 32672), (20496, 32752)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[482, 483], #[(20560, 32688), (20512, 32736)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[484, 485], #[(20544, 32704), (20528, 32720)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[486, 487], #[(20528, 32720), (20544, 32704)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[488, 489], #[(20512, 32736), (20560, 32688)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[490, 491], #[(20496, 32752), (20576, 32672)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[492, 493], #[(20480, 32768), (20592, 32656)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[462, 463], #[(4208, 16272), (4096, 16384)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[464, 465], #[(4192, 16288), (4112, 16368)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[466, 467], #[(4176, 16304), (4128, 16352)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[468, 469], #[(4160, 16320), (4144, 16336)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[470, 471], #[(4144, 16336), (4160, 16320)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[472, 473], #[(4128, 16352), (4176, 16304)], true⟩
]
private def ai_n2_3 : List AccessInfo2D := [
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[474, 475], #[(4112, 16368), (4192, 16288)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[476, 477], #[(4096, 16384), (4208, 16272)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[478, 479], #[(20592, 32656), (20480, 32768)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[480, 481], #[(20576, 32672), (20496, 32752)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[482, 483], #[(20560, 32688), (20512, 32736)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[484, 485], #[(20544, 32704), (20528, 32720)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[486, 487], #[(20528, 32720), (20544, 32704)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[488, 489], #[(20512, 32736), (20560, 32688)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[490, 491], #[(20496, 32752), (20576, 32672)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[492, 493], #[(20480, 32768), (20592, 32656)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[462, 463], #[(4208, 16272), (4096, 16384)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[464, 465], #[(4192, 16288), (4112, 16368)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[466, 467], #[(4176, 16304), (4128, 16352)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[468, 469], #[(4160, 16320), (4144, 16336)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[470, 471], #[(4144, 16336), (4160, 16320)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[472, 473], #[(4128, 16352), (4176, 16304)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[474, 475], #[(4112, 16368), (4192, 16288)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[476, 477], #[(4096, 16384), (4208, 16272)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[478, 479], #[(20592, 32656), (20480, 32768)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[480, 481], #[(20576, 32672), (20496, 32752)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[482, 483], #[(20560, 32688), (20512, 32736)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[484, 485], #[(20544, 32704), (20528, 32720)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[486, 487], #[(20528, 32720), (20544, 32704)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[488, 489], #[(20512, 32736), (20560, 32688)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[490, 491], #[(20496, 32752), (20576, 32672)], true⟩,
  ⟨7, 7, true, 2, 0, 2, false, 0, 1, none, #[492, 493], #[(20480, 32768), (20592, 32656)], true⟩
]
private def sk_n2_0 : List SyncKey2D := [
  ⟨0, [3, 0, 1], [3, 0, 1], [3, 0, 1], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 1], [3, 0, 1], [3, 0, 1], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 1], [3, 0, 1], [3, 0, 1], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 1], [3, 0, 1], [3, 0, 1], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 1], [3, 0, 1], [3, 0, 1], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 1], [3, 0, 1], [3, 0, 1], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 2], [3, 0, 2], [3, 0, 2], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 2], [3, 0, 2], [3, 0, 2], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 2], [3, 0, 2], [3, 0, 2], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 2], [3, 0, 2], [3, 0, 2], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 2], [3, 0, 2], [3, 0, 2], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 2], [3, 0, 2], [3, 0, 2], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 4], [3, 0, 4], [3, 0, 4], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 4], [3, 0, 4], [3, 0, 4], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 4], [3, 0, 4], [3, 0, 4], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 4], [3, 0, 4], [3, 0, 4], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 4], [3, 0, 4], [3, 0, 4], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 4], [3, 0, 4], [3, 0, 4], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 5], [3, 0, 5], [3, 0, 5], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 5], [3, 0, 5], [3, 0, 5], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 5], [3, 0, 5], [3, 0, 5], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 5], [3, 0, 5], [3, 0, 5], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 5], [3, 0, 5], [3, 0, 5], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 5], [3, 0, 5], [3, 0, 5], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 9], [3, 0, 9], [3, 0, 9], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 9], [3, 0, 9], [3, 0, 9], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 9], [3, 0, 9], [3, 0, 9], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 9], [3, 0, 9], [3, 0, 9], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 9], [3, 0, 9], [3, 0, 9], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 9], [3, 0, 9], [3, 0, 9], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 10], [3, 0, 10], [3, 0, 10], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 10], [3, 0, 10], [3, 0, 10], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 10], [3, 0, 10], [3, 0, 10], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 10], [3, 0, 10], [3, 0, 10], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 10], [3, 0, 10], [3, 0, 10], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 10], [3, 0, 10], [3, 0, 10], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 14], [3, 0, 14], [3, 0, 14], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 14], [3, 0, 14], [3, 0, 14], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 14], [3, 0, 14], [3, 0, 14], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 14], [3, 0, 14], [3, 0, 14], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 14], [3, 0, 14], [3, 0, 14], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 14], [3, 0, 14], [3, 0, 14], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 15], [3, 0, 15], [3, 0, 15], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 15], [3, 0, 15], [3, 0, 15], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 15], [3, 0, 15], [3, 0, 15], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 15], [3, 0, 15], [3, 0, 15], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 15], [3, 0, 15], [3, 0, 15], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 15], [3, 0, 15], [3, 0, 15], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 19], [3, 0, 19], [3, 0, 19], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 19], [3, 0, 19], [3, 0, 19], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 19], [3, 0, 19], [3, 0, 19], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 19], [3, 0, 19], [3, 0, 19], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 19], [3, 0, 19], [3, 0, 19], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 19], [3, 0, 19], [3, 0, 19], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨0, [3, 0, 20], [3, 0, 20], [3, 0, 20], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨0, [3, 0, 20], [3, 0, 20], [3, 0, 20], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨0, [3, 0, 20], [3, 0, 20], [3, 0, 20], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨0, [3, 0, 20], [3, 0, 20], [3, 0, 20], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨0, [3, 0, 20], [3, 0, 20], [3, 0, 20], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨0, [3, 0, 20], [3, 0, 20], [3, 0, 20], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨2, [18, 1, 4], [18, 1, 4], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨2, [18, 1, 4], [18, 1, 4], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨2, [18, 1, 4], [18, 1, 4], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨2, [18, 1, 4], [18, 1, 4], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩
]
private def sk_n2_1 : List SyncKey2D := [
  ⟨2, [18, 1, 4], [18, 1, 4], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨2, [18, 1, 4], [18, 1, 4], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨2, [18, 1, 7], [18, 1, 7], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨2, [18, 1, 7], [18, 1, 7], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨2, [18, 1, 7], [18, 1, 7], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨2, [18, 1, 7], [18, 1, 7], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨2, [18, 1, 7], [18, 1, 7], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨2, [18, 1, 7], [18, 1, 7], [18, 1, 10], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨2, [18, 1, 18], [18, 1, 18], [18, 1, 21], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨2, [18, 1, 18], [18, 1, 18], [18, 1, 21], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨2, [18, 1, 18], [18, 1, 18], [18, 1, 21], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨2, [18, 1, 18], [18, 1, 18], [18, 1, 21], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨2, [18, 1, 18], [18, 1, 18], [18, 1, 21], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨2, [18, 1, 18], [18, 1, 18], [18, 1, 21], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨2, [18, 1, 29], [18, 1, 29], [18, 1, 32], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨2, [18, 1, 29], [18, 1, 29], [18, 1, 32], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨2, [18, 1, 29], [18, 1, 29], [18, 1, 32], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨2, [18, 1, 29], [18, 1, 29], [18, 1, 32], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨2, [18, 1, 29], [18, 1, 29], [18, 1, 32], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨2, [18, 1, 29], [18, 1, 29], [18, 1, 32], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨2, [18, 1, 40], [18, 1, 40], [18, 1, 43], 0, true, true, 2, 0, 2, true, 3, 2, 0, 0⟩,
  ⟨2, [18, 1, 40], [18, 1, 40], [18, 1, 43], 0, true, true, 2, 0, 2, true, 3, 2, 0, 1⟩,
  ⟨2, [18, 1, 40], [18, 1, 40], [18, 1, 43], 0, true, true, 2, 0, 2, true, 3, 1, 0, 2⟩,
  ⟨2, [18, 1, 40], [18, 1, 40], [18, 1, 43], 0, true, true, 2, 0, 2, true, 3, 2, 1, 0⟩,
  ⟨2, [18, 1, 40], [18, 1, 40], [18, 1, 43], 0, true, true, 2, 0, 2, true, 3, 2, 1, 1⟩,
  ⟨2, [18, 1, 40], [18, 1, 40], [18, 1, 43], 0, true, true, 2, 0, 2, true, 3, 1, 1, 2⟩,
  ⟨4, [3, 0, 1], [3, 0, 1], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 0⟩,
  ⟨4, [3, 0, 1], [3, 0, 1], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 2⟩,
  ⟨4, [3, 0, 1], [3, 0, 1], [], 0, false, true, 2, 0, 2, true, 6, 1, 0, 4⟩,
  ⟨4, [3, 0, 1], [3, 0, 1], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 0⟩,
  ⟨4, [3, 0, 1], [3, 0, 1], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 2⟩,
  ⟨4, [3, 0, 1], [3, 0, 1], [], 0, false, true, 2, 0, 2, true, 6, 1, 1, 4⟩,
  ⟨4, [3, 0, 2], [3, 0, 2], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 0⟩,
  ⟨4, [3, 0, 2], [3, 0, 2], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 2⟩,
  ⟨4, [3, 0, 2], [3, 0, 2], [], 0, false, true, 2, 0, 2, true, 6, 1, 0, 4⟩,
  ⟨4, [3, 0, 2], [3, 0, 2], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 0⟩,
  ⟨4, [3, 0, 2], [3, 0, 2], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 2⟩,
  ⟨4, [3, 0, 2], [3, 0, 2], [], 0, false, true, 2, 0, 2, true, 6, 1, 1, 4⟩,
  ⟨4, [3, 0, 3], [3, 0, 3], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 0⟩,
  ⟨4, [3, 0, 3], [3, 0, 3], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 2⟩,
  ⟨4, [3, 0, 3], [3, 0, 3], [], 0, false, true, 2, 0, 2, true, 6, 1, 0, 4⟩,
  ⟨4, [3, 0, 3], [3, 0, 3], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 0⟩,
  ⟨4, [3, 0, 3], [3, 0, 3], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 2⟩,
  ⟨4, [3, 0, 3], [3, 0, 3], [], 0, false, true, 2, 0, 2, true, 6, 1, 1, 4⟩,
  ⟨4, [3, 0, 4], [3, 0, 4], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 0⟩,
  ⟨4, [3, 0, 4], [3, 0, 4], [], 0, false, true, 2, 0, 2, true, 6, 2, 0, 2⟩,
  ⟨4, [3, 0, 4], [3, 0, 4], [], 0, false, true, 2, 0, 2, true, 6, 1, 0, 4⟩,
  ⟨4, [3, 0, 4], [3, 0, 4], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 0⟩,
  ⟨4, [3, 0, 4], [3, 0, 4], [], 0, false, true, 2, 0, 2, true, 6, 2, 1, 2⟩,
  ⟨4, [3, 0, 4], [3, 0, 4], [], 0, false, true, 2, 0, 2, true, 6, 1, 1, 4⟩,
  ⟨6, [2], [2], [], 0, false, false, 1, 0, 0, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 2], [2, 2], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 2], [2, 2], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 3], [2, 3], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 3], [2, 3], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 5], [2, 5], [2, 10], 0, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 5], [2, 5], [2, 10], 0, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 7], [2, 7], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 7], [2, 7], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 9], [2, 9], [2, 14], 0, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 9], [2, 9], [2, 14], 0, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 11], [2, 11], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 11], [2, 11], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 13], [2, 13], [2, 18], 0, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩
]
private def sk_n2_2 : List SyncKey2D := [
  ⟨6, [2, 13], [2, 13], [2, 18], 0, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 15], [2, 15], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 15], [2, 15], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 17], [2, 17], [2, 22], 0, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 17], [2, 17], [2, 22], 0, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 19], [2, 19], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 19], [2, 19], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 21], [2, 21], [2, 26], 0, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 21], [2, 21], [2, 26], 0, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 23], [2, 23], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 23], [2, 23], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 25], [2, 25], [2, 30], 0, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 25], [2, 25], [2, 30], 0, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 27], [2, 27], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 27], [2, 27], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 29], [2, 29], [2, 1], 1, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 29], [2, 29], [2, 1], 1, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 31], [2, 31], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 31], [2, 31], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 32], [2, 32], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 32], [2, 32], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨6, [2, 34], [2, 34], [2, 6], 1, true, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨6, [2, 34], [2, 34], [2, 6], 1, true, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2], [2], [], 0, false, false, 1, 0, 0, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 2], [2, 2], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 2], [2, 2], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 3], [2, 3], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 3], [2, 3], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 6], [2, 6], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 6], [2, 6], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 9], [2, 9], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 9], [2, 9], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 12], [2, 12], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 12], [2, 12], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 15], [2, 15], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 15], [2, 15], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 18], [2, 18], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 18], [2, 18], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 21], [2, 21], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 21], [2, 21], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 24], [2, 24], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 24], [2, 24], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩,
  ⟨7, [2, 25], [2, 25], [], 0, false, true, 2, 0, 2, false, 1, 0, 0, 0⟩,
  ⟨7, [2, 25], [2, 25], [], 0, false, true, 2, 0, 2, false, 1, 0, 1, 0⟩
]
private def sid_n2_0 : List (List Nat) := [
  [0, 0, 0, 0, 1, 0],
  [0, 2, 0, 0, 0, 3],
  [0, 0, 4, 5, 0, 0],
  [6, 0, 0, 0, 7, 0],
  [0, 8, 0, 0, 0, 9],
  [0, 0, 10, 11, 0, 0],
  [12, 0, 0, 0, 13, 0],
  [0, 14, 0, 0, 0, 15],
  [0, 0, 16, 17, 0, 0],
  [18, 0, 0, 0, 19, 0],
  [0, 20, 0, 0, 0, 21],
  [0, 0, 22, 23, 0, 0],
  [0, 0, 24, 25, 0, 0],
  [26, 0, 0, 0, 27, 0],
  [0, 28, 0, 0, 0, 29],
  [0, 0, 30, 31, 0, 0],
  [32, 0, 0, 0, 33, 0],
  [0, 34, 0, 0, 0, 35],
  [0, 36, 0, 0, 0, 37],
  [0, 0, 38, 39, 0, 0],
  [40, 0, 0, 0, 41, 0],
  [0, 42, 0, 0, 0, 43],
  [0, 0, 44, 45, 0, 0],
  [46, 0, 0, 0, 47, 0],
  [48, 0, 0, 0, 49, 0],
  [0, 50, 0, 0, 0, 51],
  [0, 0, 52, 53, 0, 0],
  [54, 0, 0, 0, 55, 0],
  [0, 56, 0, 0, 0, 57],
  [0, 0, 58, 59, 0, 0],
  [60, 61, 62, 63, 64, 65],
  [60, 61, 62, 63, 64, 65],
  [60, 61, 62, 63, 64, 65],
  [66, 67, 68, 69, 70, 71],
  [66, 67, 68, 69, 70, 71],
  [66, 67, 68, 69, 70, 71],
  [66, 67, 68, 69, 70, 71],
  [66, 67, 68, 69, 70, 71],
  [66, 67, 68, 69, 70, 71],
  [66, 67, 68, 69, 70, 71],
  [66, 67, 68, 69, 70, 71],
  [72, 73, 74, 75, 76, 77],
  [72, 73, 74, 75, 76, 77],
  [72, 73, 74, 75, 76, 77],
  [72, 73, 74, 75, 76, 77],
  [72, 73, 74, 75, 76, 77],
  [72, 73, 74, 75, 76, 77],
  [72, 73, 74, 75, 76, 77],
  [72, 73, 74, 75, 76, 77],
  [78, 79, 80, 81, 82, 83],
  [78, 79, 80, 81, 82, 83],
  [78, 79, 80, 81, 82, 83],
  [78, 79, 80, 81, 82, 83],
  [78, 79, 80, 81, 82, 83],
  [78, 79, 80, 81, 82, 83],
  [78, 79, 80, 81, 82, 83],
  [78, 79, 80, 81, 82, 83],
  [84, 85, 86, 87, 88, 89],
  [84, 85, 86, 87, 88, 89],
  [84, 85, 86, 87, 88, 89],
  [84, 85, 86, 87, 88, 89],
  [84, 85, 86, 87, 88, 89],
  [84, 85, 86, 87, 88, 89],
  [84, 85, 86, 87, 88, 89]
]
private def sid_n2_1 : List (List Nat) := [
  [84, 85, 86, 87, 88, 89],
  [90, 0, 91, 0, 92, 0, 93, 0, 94, 0, 95, 0],
  [90, 0, 91, 0, 92, 0, 93, 0, 94, 0, 95, 0],
  [90, 0, 91, 0, 92, 0, 93, 0, 94, 0, 95, 0],
  [90, 0, 91, 0, 92, 0, 93, 0, 94, 0, 95, 0],
  [96, 0, 97, 0, 98, 0, 99, 0, 100, 0, 101, 0],
  [96, 0, 97, 0, 98, 0, 99, 0, 100, 0, 101, 0],
  [96, 0, 97, 0, 98, 0, 99, 0, 100, 0, 101, 0],
  [96, 0, 97, 0, 98, 0, 99, 0, 100, 0, 101, 0],
  [96, 0, 97, 0, 98, 0, 99, 0, 100, 0, 101, 0],
  [102, 0, 103, 0, 104, 0, 105, 0, 106, 0, 107, 0],
  [102, 0, 103, 0, 104, 0, 105, 0, 106, 0, 107, 0],
  [102, 0, 103, 0, 104, 0, 105, 0, 106, 0, 107, 0],
  [102, 0, 103, 0, 104, 0, 105, 0, 106, 0, 107, 0],
  [102, 0, 103, 0, 104, 0, 105, 0, 106, 0, 107, 0],
  [108, 0, 109, 0, 110, 0, 111, 0, 112, 0, 113, 0],
  [114],
  [115, 116],
  [115, 116],
  [117, 118],
  [117, 118],
  [117, 118],
  [117, 118],
  [117, 118],
  [117, 118],
  [119, 120],
  [121, 122],
  [121, 122],
  [121, 122],
  [121, 122],
  [121, 122],
  [121, 122],
  [121, 122],
  [121, 122],
  [123, 124],
  [125, 126],
  [125, 126],
  [125, 126],
  [125, 126],
  [125, 126],
  [125, 126],
  [125, 126],
  [125, 126],
  [127, 128],
  [129, 130],
  [129, 130],
  [129, 130],
  [129, 130],
  [129, 130],
  [129, 130],
  [129, 130],
  [129, 130],
  [131, 132],
  [133, 134],
  [133, 134],
  [133, 134],
  [133, 134],
  [133, 134],
  [133, 134],
  [133, 134],
  [133, 134],
  [135, 136],
  [137, 138],
  [137, 138]
]
private def sid_n2_2 : List (List Nat) := [
  [137, 138],
  [137, 138],
  [137, 138],
  [137, 138],
  [137, 138],
  [137, 138],
  [139, 140],
  [141, 142],
  [141, 142],
  [141, 142],
  [141, 142],
  [141, 142],
  [141, 142],
  [141, 142],
  [141, 142],
  [143, 144],
  [145, 146],
  [145, 146],
  [145, 146],
  [145, 146],
  [145, 146],
  [145, 146],
  [145, 146],
  [147, 148],
  [149, 150],
  [151],
  [152, 153],
  [152, 153],
  [154, 155],
  [154, 155],
  [154, 155],
  [154, 155],
  [154, 155],
  [154, 155],
  [156, 157],
  [156, 157],
  [156, 157],
  [156, 157],
  [156, 157],
  [156, 157],
  [156, 157],
  [156, 157],
  [158, 159],
  [158, 159],
  [158, 159],
  [158, 159],
  [158, 159],
  [158, 159],
  [158, 159],
  [158, 159],
  [160, 161],
  [160, 161],
  [160, 161],
  [160, 161],
  [160, 161],
  [160, 161],
  [160, 161],
  [160, 161],
  [162, 163],
  [162, 163],
  [162, 163],
  [162, 163],
  [162, 163],
  [162, 163]
]
private def sid_n2_3 : List (List Nat) := [
  [162, 163],
  [162, 163],
  [164, 165],
  [164, 165],
  [164, 165],
  [164, 165],
  [164, 165],
  [164, 165],
  [164, 165],
  [164, 165],
  [166, 167],
  [166, 167],
  [166, 167],
  [166, 167],
  [166, 167],
  [166, 167],
  [166, 167],
  [166, 167],
  [168, 169],
  [168, 169],
  [168, 169],
  [168, 169],
  [168, 169],
  [168, 169],
  [168, 169],
  [170, 171]
]
private def re_n2_0 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨3, .zero, .x2 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨3, .zero, .x2 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨3, .zero, .x2 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (0, 1), .syncOneDir true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (some (1, 0), .syncOneDir false ⟨[⟨3, .zero, .x2 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨51, .zero, .x2 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨51, .zero, .x2 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨51, .zero, .x2 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (0, 60), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 94, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 94, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 95, .zero, .const 0⟩], [64], none⟩)])]),
  (some (0, 64), .syncOneDir true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 5⟩, ⟨288, .zero, .const 5, 143, .zero, .const 0⟩], [64], none⟩),
  (some (1, 60), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (1, 64), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .const 4⟩, ⟨302, .zero, .const 4, 191, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .const 4⟩, ⟨302, .zero, .const 4, 191, .zero, .const 0⟩], [64], none⟩)])]),
  (some (0, 90), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (0, 94), .syncOneDir true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 5⟩], [], none⟩),
  (some (1, 90), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (1, 94), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (0, 96), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨3, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (0, 100), .syncOneDir true ⟨[⟨3, .zero, .x1 0, 279, .zero, .const 5⟩], [], none⟩),
  (some (1, 96), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (1, 100), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨51, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨4, .zero, .x2 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨4, .zero, .x2 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨4, .zero, .x2 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (2, 3), .syncOneDir true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩),
  (some (3, 2), .syncOneDir false ⟨[⟨4, .zero, .x2 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [64, 32], none⟩ ⟨[⟨52, .zero, .x2 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩, ⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [64, 32], none⟩ [(0, .singletonSelf)])]),
  (some (2, 61), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨289, .zero, .const 0, 96, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨289, .zero, .lin ⟨0, 2, 0, 0⟩, 97, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 4⟩, ⟨289, .zero, .const 4, 98, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 4⟩, ⟨289, .zero, .const 4, 98, .zero, .const 0⟩], [64], none⟩)])]),
  (some (2, 65), .syncOneDir true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 4⟩, ⟨288, .zero, .const 5, 143, .zero, .const 0⟩], [64], none⟩),
  (some (3, 61), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (3, 65), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨303, .zero, .lin ⟨0, 2, 0, 1⟩, 192, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 1⟩, 190, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨303, .zero, .lin ⟨0, 2, 0, 1⟩, 193, .zero, .const 0⟩], [64], none⟩)])]),
  (some (2, 91), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (2, 95), .syncOneDir true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 4⟩], [], none⟩),
  (some (3, 91), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (3, 95), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (2, 97), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨4, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (2, 101), .syncOneDir true ⟨[⟨4, .zero, .x1 0, 280, .zero, .const 4⟩], [], none⟩),
  (some (3, 97), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (3, 101), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨52, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])])
]
private def re_n2_1 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [64, 32], none⟩ ⟨[⟨5, .zero, .x2 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [64, 32], none⟩ [(0, .singletonSelf)])]),
  (some (4, 5), .syncOneDir true ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (some (5, 4), .syncOneDir false ⟨[⟨5, .zero, .x2 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨53, .zero, .x2 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨53, .zero, .x2 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨53, .zero, .x2 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (4, 62), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨290, .zero, .lin ⟨0, 2, 0, 1⟩, 99, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 2⟩, 94, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨290, .zero, .lin ⟨0, 2, 0, 1⟩, 100, .zero, .const 0⟩], [64], none⟩)])]),
  (some (4, 63), .syncOneDir true ⟨[⟨5, .zero, .x1 0, 281, .zero, .const 4⟩, ⟨288, .zero, .const 5, 143, .zero, .const 0⟩], [64], none⟩),
  (some (5, 62), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (5, 63), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨304, .zero, .const 0, 194, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨304, .zero, .lin ⟨0, 2, 0, 0⟩, 195, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨304, .zero, .lin ⟨0, 2, 0, 0⟩, 196, .zero, .const 0⟩], [64], none⟩)])]),
  (some (4, 92), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (4, 93), .syncOneDir true ⟨[⟨5, .zero, .x1 0, 281, .zero, .const 4⟩], [], none⟩),
  (some (5, 92), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (5, 93), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (4, 98), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨5, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (4, 99), .syncOneDir true ⟨[⟨5, .zero, .x1 0, 281, .zero, .const 4⟩], [], none⟩),
  (some (5, 98), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (5, 99), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨53, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨6, .zero, .x2 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨6, .zero, .x2 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨6, .zero, .x2 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (6, 7), .syncOneDir true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (some (7, 6), .syncOneDir false ⟨[⟨6, .zero, .x2 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨54, .zero, .x2 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨54, .zero, .x2 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨54, .zero, .x2 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (6, 60), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 0⟩, ⟨288, .zero, .const 0, 93, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 94, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 94, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 0⟩, 95, .zero, .const 0⟩], [64], none⟩)])]),
  (some (6, 64), .syncOneDir true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 5⟩, ⟨288, .zero, .const 5, 143, .zero, .const 0⟩], [64], none⟩),
  (some (7, 60), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (7, 64), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .const 4⟩, ⟨302, .zero, .const 4, 191, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .const 4⟩, ⟨302, .zero, .const 4, 191, .zero, .const 0⟩], [64], none⟩)])]),
  (some (6, 96), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (6, 100), .syncOneDir true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 5⟩], [], none⟩),
  (some (7, 96), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (7, 100), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (6, 102), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (6, 106), .syncOneDir true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 5⟩], [], none⟩),
  (some (7, 102), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (7, 106), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])])
]
private def re_n2_2 : List RuleEntry2DFast := [
  (some (6, 108), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨6, .zero, .x1 0, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (6, 112), .syncOneDir true ⟨[⟨6, .zero, .x1 0, 279, .zero, .const 5⟩], [], none⟩),
  (some (7, 108), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (7, 112), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨54, .zero, .x1 0, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨7, .zero, .x2 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨7, .zero, .x2 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨7, .zero, .x2 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (8, 9), .syncOneDir true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [64, 32], none⟩),
  (some (9, 8), .syncOneDir false ⟨[⟨7, .zero, .x2 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [64, 32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [64, 32], none⟩ ⟨[⟨55, .zero, .x2 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩, ⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [64, 32], none⟩ [(0, .singletonSelf)])]),
  (some (8, 61), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨289, .zero, .const 0, 96, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 0⟩, ⟨288, .zero, .const 1, 94, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨289, .zero, .lin ⟨0, 2, 0, 0⟩, 97, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 4⟩, ⟨289, .zero, .const 4, 98, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 4⟩, ⟨289, .zero, .const 4, 98, .zero, .const 0⟩], [64], none⟩)])]),
  (some (8, 65), .syncOneDir true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 4⟩, ⟨288, .zero, .const 5, 143, .zero, .const 0⟩], [64], none⟩),
  (some (9, 61), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (9, 65), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨303, .zero, .lin ⟨0, 2, 0, 1⟩, 192, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 1⟩, 190, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨303, .zero, .lin ⟨0, 2, 0, 1⟩, 193, .zero, .const 0⟩], [64], none⟩)])]),
  (some (8, 97), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (8, 101), .syncOneDir true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 4⟩], [], none⟩),
  (some (9, 97), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (9, 101), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (8, 103), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (8, 107), .syncOneDir true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 4⟩], [], none⟩),
  (some (9, 103), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (9, 107), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (8, 109), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨7, .zero, .x1 0, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (8, 113), .syncOneDir true ⟨[⟨7, .zero, .x1 0, 280, .zero, .const 4⟩], [], none⟩),
  (some (9, 109), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (9, 113), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨55, .zero, .x1 0, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [64, 32], none⟩ ⟨[⟨8, .zero, .x2 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [64, 32], none⟩ [(0, .singletonSelf)])]),
  (some (10, 11), .syncOneDir true ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (some (11, 10), .syncOneDir false ⟨[⟨8, .zero, .x2 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [64, 32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [64, 32], none⟩), (0, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [64, 32], none⟩), (1, 0, .syncChain false ⟨[⟨56, .zero, .x2 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [64, 32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [64, 32], none⟩), (2, 0, .syncChain false ⟨[⟨56, .zero, .x2 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [64, 32], none⟩), (2, 1, .syncChain false ⟨[⟨56, .zero, .x2 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [64, 32], none⟩), (2, 2, .singletonSelf)])]),
  (some (10, 62), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨290, .zero, .lin ⟨0, 2, 0, 1⟩, 99, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨288, .zero, .lin ⟨0, 2, 0, 2⟩, 94, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 2, 0, 1⟩⟩, ⟨290, .zero, .lin ⟨0, 2, 0, 1⟩, 100, .zero, .const 0⟩], [64], none⟩)])]),
  (some (10, 63), .syncOneDir true ⟨[⟨8, .zero, .x1 0, 281, .zero, .const 4⟩, ⟨288, .zero, .const 5, 143, .zero, .const 0⟩], [64], none⟩),
  (some (11, 62), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (11, 63), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨304, .zero, .const 0, 194, .zero, .const 0⟩], [64], none⟩), (0, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (0, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .const 0⟩, ⟨302, .zero, .const 0, 189, .zero, .const 0⟩], [64], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨304, .zero, .lin ⟨0, 2, 0, 0⟩, 195, .zero, .const 0⟩], [64], none⟩), (1, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨302, .zero, .lin ⟨0, 2, 0, 0⟩, 190, .zero, .const 0⟩], [64], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 2, 0, 0⟩⟩, ⟨304, .zero, .lin ⟨0, 2, 0, 0⟩, 196, .zero, .const 0⟩], [64], none⟩)])])
]
private def re_n2_3 : List RuleEntry2DFast := [
  (some (10, 98), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (10, 99), .syncOneDir true ⟨[⟨8, .zero, .x1 0, 281, .zero, .const 4⟩], [], none⟩),
  (some (11, 98), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (11, 99), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (10, 104), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (10, 105), .syncOneDir true ⟨[⟨8, .zero, .x1 0, 281, .zero, .const 4⟩], [], none⟩),
  (some (11, 104), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (11, 105), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (some (10, 110), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩ ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩ [(0, .syncChain true ⟨[⟨8, .zero, .x1 0, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [], none⟩)])]),
  (some (10, 111), .syncOneDir true ⟨[⟨8, .zero, .x1 0, 281, .zero, .const 4⟩], [], none⟩),
  (some (11, 110), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (11, 111), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨56, .zero, .x1 0, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨12, .zero, .x2 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨12, .zero, .x2 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨12, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (12, 13), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (13, 12), .syncOneDir false ⟨[⟨12, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨60, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨60, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨60, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (12, 24), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨22, .zero, .x2 0, 117, .zero, .const 0⟩, ⟨125, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨22, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨22, .zero, .x2 0, 118, .zero, .const 0⟩, ⟨126, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (12, 25), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (13, 24), .syncOneDir false ⟨[⟨22, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (13, 25), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨69, .zero, .x2 0, 213, .zero, .const 0⟩, ⟨221, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨69, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨69, .zero, .x2 0, 214, .zero, .const 0⟩, ⟨222, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨69, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨69, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨69, .zero, .x2 0, 215, .zero, .const 0⟩, ⟨223, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (12, 36), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨32, .zero, .x2 0, 117, .zero, .const 0⟩, ⟨125, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨32, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨32, .zero, .x2 0, 118, .zero, .const 0⟩, ⟨126, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (12, 37), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (13, 36), .syncOneDir false ⟨[⟨32, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (13, 37), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨78, .zero, .x2 0, 214, .zero, .const 0⟩, ⟨222, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨78, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨78, .zero, .x2 0, 215, .zero, .const 0⟩, ⟨223, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (12, 48), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 117, .zero, .const 0⟩, ⟨125, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨42, .zero, .x2 0, 118, .zero, .const 0⟩, ⟨126, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (12, 49), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (13, 48), .syncOneDir false ⟨[⟨42, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (13, 49), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 214, .zero, .const 0⟩, ⟨222, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨87, .zero, .x2 0, 215, .zero, .const 0⟩, ⟨223, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (12, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (12, 70), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (13, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (13, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_4 : List RuleEntry2DFast := [
  (some (12, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (12, 75), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (13, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (13, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨230, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (12, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (12, 83), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (13, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (13, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨251, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (12, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (12, 88), .syncOneDir true ⟨[⟨12, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (13, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (13, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨60, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨13, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨13, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨13, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (14, 15), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (15, 14), .syncOneDir false ⟨[⟨13, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨61, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (14, 26), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨23, .zero, .x2 0, 119, .zero, .const 0⟩, ⟨127, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨23, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨23, .zero, .x2 0, 120, .zero, .const 0⟩, ⟨128, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨23, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨23, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨23, .zero, .x2 0, 121, .zero, .const 0⟩, ⟨129, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (14, 27), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (15, 26), .syncOneDir false ⟨[⟨23, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (15, 27), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨70, .zero, .x2 0, 216, .zero, .const 0⟩, ⟨224, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨70, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨70, .zero, .x2 0, 217, .zero, .const 0⟩, ⟨225, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (14, 38), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨33, .zero, .x2 0, 120, .zero, .const 0⟩, ⟨128, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨33, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨33, .zero, .x2 0, 121, .zero, .const 0⟩, ⟨129, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (14, 39), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (15, 38), .syncOneDir false ⟨[⟨33, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (15, 39), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨79, .zero, .x2 0, 216, .zero, .const 0⟩, ⟨224, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨79, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨79, .zero, .x2 0, 217, .zero, .const 0⟩, ⟨225, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (14, 50), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 120, .zero, .const 0⟩, ⟨128, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨43, .zero, .x2 0, 121, .zero, .const 0⟩, ⟨129, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (14, 51), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (15, 50), .syncOneDir false ⟨[⟨43, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩),
  (some (15, 51), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨88, .zero, .x2 0, 217, .zero, .const 0⟩, ⟨225, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (14, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (14, 71), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (15, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (15, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_5 : List RuleEntry2DFast := [
  (some (14, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (14, 76), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (15, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (15, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])]),
  (some (14, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (14, 81), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (15, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (15, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨61, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])]),
  (some (14, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (14, 89), .syncOneDir true ⟨[⟨13, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (15, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩)])]),
  (some (15, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨61, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨14, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (16, 17), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (17, 16), .syncOneDir false ⟨[⟨14, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨62, .zero, .x2 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨62, .zero, .x2 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨62, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (16, 28), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨24, .zero, .x2 0, 122, .zero, .const 0⟩, ⟨130, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨24, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨24, .zero, .x2 0, 123, .zero, .const 0⟩, ⟨131, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (16, 29), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (17, 28), .syncOneDir false ⟨[⟨24, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (17, 29), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨71, .zero, .x2 0, 219, .zero, .const 0⟩, ⟨226, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨71, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨71, .zero, .x2 0, 220, .zero, .const 0⟩, ⟨227, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (16, 40), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨34, .zero, .x2 0, 122, .zero, .const 0⟩, ⟨130, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨34, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨34, .zero, .x2 0, 123, .zero, .const 0⟩, ⟨131, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (16, 41), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (17, 40), .syncOneDir false ⟨[⟨34, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (17, 41), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨202, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨80, .zero, .x2 0, 219, .zero, .const 0⟩, ⟨226, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨80, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨80, .zero, .x2 0, 220, .zero, .const 0⟩, ⟨227, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (16, 52), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨44, .zero, .x2 0, 123, .zero, .const 0⟩, ⟨131, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (16, 53), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (17, 52), .syncOneDir false ⟨[⟨44, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (17, 53), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨202, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 219, .zero, .const 0⟩, ⟨226, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨89, .zero, .x2 0, 220, .zero, .const 0⟩, ⟨227, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (16, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (16, 69), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (17, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (17, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_6 : List RuleEntry2DFast := [
  (some (16, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (16, 77), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (17, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (17, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨234, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (16, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (16, 82), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (17, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (17, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (16, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (16, 87), .syncOneDir true ⟨[⟨14, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (17, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (17, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨62, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨15, .zero, .x2 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨15, .zero, .x2 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨15, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (18, 19), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (19, 18), .syncOneDir false ⟨[⟨15, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨63, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨63, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨63, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (18, 30), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨25, .zero, .x2 0, 117, .zero, .const 0⟩, ⟨125, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨25, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨25, .zero, .x2 0, 118, .zero, .const 0⟩, ⟨126, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (18, 31), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (19, 30), .syncOneDir false ⟨[⟨25, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (19, 31), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨72, .zero, .x2 0, 213, .zero, .const 0⟩, ⟨221, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨72, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨72, .zero, .x2 0, 214, .zero, .const 0⟩, ⟨222, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨72, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨72, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨72, .zero, .x2 0, 215, .zero, .const 0⟩, ⟨223, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (18, 42), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨35, .zero, .x2 0, 117, .zero, .const 0⟩, ⟨125, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨35, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨35, .zero, .x2 0, 118, .zero, .const 0⟩, ⟨126, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (18, 43), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (19, 42), .syncOneDir false ⟨[⟨35, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (19, 43), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨81, .zero, .x2 0, 214, .zero, .const 0⟩, ⟨222, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨81, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨81, .zero, .x2 0, 215, .zero, .const 0⟩, ⟨223, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (18, 54), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩, ⟨101, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 117, .zero, .const 0⟩, ⟨125, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨45, .zero, .x2 0, 118, .zero, .const 0⟩, ⟨126, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (18, 55), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (19, 54), .syncOneDir false ⟨[⟨45, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (19, 55), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 214, .zero, .const 0⟩, ⟨222, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨90, .zero, .x2 0, 215, .zero, .const 0⟩, ⟨223, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (18, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (18, 70), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (19, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (19, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_7 : List RuleEntry2DFast := [
  (some (18, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (18, 75), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (19, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (19, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨230, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (18, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (18, 83), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (19, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (19, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨251, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (18, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 93, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (18, 88), .syncOneDir true ⟨[⟨15, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (19, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (19, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨63, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨16, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨16, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨16, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (20, 21), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (21, 20), .syncOneDir false ⟨[⟨16, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨64, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (20, 32), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨26, .zero, .x2 0, 119, .zero, .const 0⟩, ⟨127, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨26, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨26, .zero, .x2 0, 120, .zero, .const 0⟩, ⟨128, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨26, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨26, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨26, .zero, .x2 0, 121, .zero, .const 0⟩, ⟨129, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (20, 33), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (21, 32), .syncOneDir false ⟨[⟨26, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (21, 33), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨73, .zero, .x2 0, 216, .zero, .const 0⟩, ⟨224, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨73, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨73, .zero, .x2 0, 217, .zero, .const 0⟩, ⟨225, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (20, 44), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨36, .zero, .x2 0, 120, .zero, .const 0⟩, ⟨128, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨36, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨36, .zero, .x2 0, 121, .zero, .const 0⟩, ⟨129, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (20, 45), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (21, 44), .syncOneDir false ⟨[⟨36, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (21, 45), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨82, .zero, .x2 0, 216, .zero, .const 0⟩, ⟨224, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨82, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨82, .zero, .x2 0, 217, .zero, .const 0⟩, ⟨225, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (20, 56), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 120, .zero, .const 0⟩, ⟨128, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨46, .zero, .x2 0, 121, .zero, .const 0⟩, ⟨129, .zero, .const 0, 1, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (20, 57), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (21, 56), .syncOneDir false ⟨[⟨46, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩),
  (some (21, 57), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨91, .zero, .x2 0, 217, .zero, .const 0⟩, ⟨225, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (20, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (20, 71), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (21, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (21, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_8 : List RuleEntry2DFast := [
  (some (20, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (20, 76), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (21, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (21, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])]),
  (some (20, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (20, 81), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (21, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (21, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨64, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])]),
  (some (20, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (20, 89), .syncOneDir true ⟨[⟨16, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (21, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩)])]),
  (some (21, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨64, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨17, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (22, 23), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (23, 22), .syncOneDir false ⟨[⟨17, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨65, .zero, .x2 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 (-1)⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨65, .zero, .x2 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨65, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (22, 34), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨27, .zero, .x2 0, 122, .zero, .const 0⟩, ⟨130, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨27, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨27, .zero, .x2 0, 123, .zero, .const 0⟩, ⟨131, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (22, 35), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (23, 34), .syncOneDir false ⟨[⟨27, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (23, 35), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨74, .zero, .x2 0, 219, .zero, .const 0⟩, ⟨226, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨74, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨74, .zero, .x2 0, 220, .zero, .const 0⟩, ⟨227, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (22, 46), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨37, .zero, .x2 0, 122, .zero, .const 0⟩, ⟨130, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨37, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨37, .zero, .x2 0, 123, .zero, .const 0⟩, ⟨131, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (22, 47), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (23, 46), .syncOneDir false ⟨[⟨37, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (23, 47), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨202, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨83, .zero, .x2 0, 219, .zero, .const 0⟩, ⟨226, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨83, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨83, .zero, .x2 0, 220, .zero, .const 0⟩, ⟨227, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (22, 58), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨47, .zero, .x2 0, 123, .zero, .const 0⟩, ⟨131, .zero, .const 0, 2, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (22, 59), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (23, 58), .syncOneDir false ⟨[⟨47, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (23, 59), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨202, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 219, .zero, .const 0⟩, ⟨226, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨92, .zero, .x2 0, 220, .zero, .const 0⟩, ⟨227, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (22, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (22, 69), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (23, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (23, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_9 : List RuleEntry2DFast := [
  (some (22, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (22, 77), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (23, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (23, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨234, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (22, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (22, 82), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (23, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (23, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (22, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (22, 87), .syncOneDir true ⟨[⟨17, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩),
  (some (23, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (23, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 194, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨65, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨22, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (24, 25), .syncOneDir true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (25, 24), .syncOneDir false ⟨[⟨22, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨69, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨69, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨69, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (24, 36), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨32, .zero, .x2 0, 141, .zero, .const 0⟩, ⟨149, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨32, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨32, .zero, .x2 0, 142, .zero, .const 0⟩, ⟨150, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (24, 37), .syncOneDir true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (25, 36), .syncOneDir false ⟨[⟨32, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩),
  (some (25, 37), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨78, .zero, .x2 0, 235, .zero, .const 0⟩, ⟨243, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨78, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨78, .zero, .x2 0, 236, .zero, .const 0⟩, ⟨244, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (24, 48), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 141, .zero, .const 0⟩, ⟨149, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨42, .zero, .x2 0, 142, .zero, .const 0⟩, ⟨150, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (24, 49), .syncOneDir true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (25, 48), .syncOneDir false ⟨[⟨42, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩),
  (some (25, 49), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 235, .zero, .const 0⟩, ⟨243, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨87, .zero, .x2 0, 236, .zero, .const 0⟩, ⟨244, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (24, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (24, 70), .syncOneDir true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (25, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (25, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (some (24, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨22, .zero, .x1 0, 117, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨22, .zero, .x1 0, 118, .zero, .const 0⟩], [], none⟩)])]),
  (some (24, 75), .syncOneDir true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (25, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (25, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨69, .zero, .x1 0, 213, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 214, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 215, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_10 : List RuleEntry2DFast := [
  (some (24, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (24, 83), .syncOneDir true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (25, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩)])]),
  (some (25, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨251, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩)])]),
  (some (24, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (24, 88), .syncOneDir true ⟨[⟨22, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (25, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (25, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨69, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨23, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨23, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨23, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (26, 27), .syncOneDir true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (27, 26), .syncOneDir false ⟨[⟨23, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨70, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨70, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨70, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (26, 38), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨33, .zero, .x2 0, 144, .zero, .const 0⟩, ⟨152, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨33, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨33, .zero, .x2 0, 145, .zero, .const 0⟩, ⟨153, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (26, 39), .syncOneDir true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (27, 38), .syncOneDir false ⟨[⟨33, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (27, 39), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨79, .zero, .x2 0, 237, .zero, .const 0⟩, ⟨245, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨79, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨79, .zero, .x2 0, 238, .zero, .const 0⟩, ⟨246, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨79, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨79, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨79, .zero, .x2 0, 239, .zero, .const 0⟩, ⟨247, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (26, 50), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 144, .zero, .const 0⟩, ⟨152, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨43, .zero, .x2 0, 145, .zero, .const 0⟩, ⟨153, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (26, 51), .syncOneDir true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (27, 50), .syncOneDir false ⟨[⟨43, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩),
  (some (27, 51), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨88, .zero, .x2 0, 238, .zero, .const 0⟩, ⟨246, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨88, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨88, .zero, .x2 0, 239, .zero, .const 0⟩, ⟨247, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (26, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (26, 71), .syncOneDir true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (27, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩)])]),
  (some (27, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨209, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩)])]),
  (some (26, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨23, .zero, .x1 0, 119, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 120, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 121, .zero, .const 0⟩], [], none⟩)])]),
  (some (26, 76), .syncOneDir true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (27, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (27, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨70, .zero, .x1 0, 216, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 217, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 218, .zero, .const 0⟩], [], none⟩)])]),
  (some (26, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩)])]),
  (some (26, 81), .syncOneDir true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (27, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (27, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨70, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨254, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩)])])
]
private def re_n2_11 : List RuleEntry2DFast := [
  (some (26, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (26, 89), .syncOneDir true ⟨[⟨23, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (27, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩)])]),
  (some (27, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨70, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨275, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨24, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨24, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨24, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (28, 29), .syncOneDir true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (29, 28), .syncOneDir false ⟨[⟨24, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨71, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (28, 40), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨34, .zero, .x2 0, 146, .zero, .const 0⟩, ⟨154, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨34, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨34, .zero, .x2 0, 147, .zero, .const 0⟩, ⟨155, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨34, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨34, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨34, .zero, .x2 0, 148, .zero, .const 0⟩, ⟨156, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (28, 41), .syncOneDir true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (29, 40), .syncOneDir false ⟨[⟨34, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (29, 41), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨80, .zero, .x2 0, 240, .zero, .const 0⟩, ⟨248, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨80, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨80, .zero, .x2 0, 241, .zero, .const 0⟩, ⟨249, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (28, 52), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨44, .zero, .x2 0, 147, .zero, .const 0⟩, ⟨155, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨44, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨44, .zero, .x2 0, 148, .zero, .const 0⟩, ⟨156, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (28, 53), .syncOneDir true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (29, 52), .syncOneDir false ⟨[⟨44, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (29, 53), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 240, .zero, .const 0⟩, ⟨248, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨89, .zero, .x2 0, 241, .zero, .const 0⟩, ⟨249, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (28, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (28, 69), .syncOneDir true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (29, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (29, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (28, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨24, .zero, .x1 0, 122, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 123, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩)])]),
  (some (28, 77), .syncOneDir true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (29, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (29, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨71, .zero, .x1 0, 219, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨71, .zero, .x1 0, 220, .zero, .const 0⟩], [], none⟩)])]),
  (some (28, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨24, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (28, 82), .syncOneDir true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (29, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (29, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (28, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨24, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (28, 87), .syncOneDir true ⟨[⟨24, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (29, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (29, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨71, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_12 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨25, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (30, 31), .syncOneDir true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (31, 30), .syncOneDir false ⟨[⟨25, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 (-1)⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨72, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨72, .zero, .x2 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨72, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (30, 42), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨35, .zero, .x2 0, 141, .zero, .const 0⟩, ⟨149, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨35, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨35, .zero, .x2 0, 142, .zero, .const 0⟩, ⟨150, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (30, 43), .syncOneDir true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (31, 42), .syncOneDir false ⟨[⟨35, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩),
  (some (31, 43), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨81, .zero, .x2 0, 235, .zero, .const 0⟩, ⟨243, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨81, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨81, .zero, .x2 0, 236, .zero, .const 0⟩, ⟨244, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (30, 54), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 141, .zero, .const 0⟩, ⟨149, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨45, .zero, .x2 0, 142, .zero, .const 0⟩, ⟨150, .zero, .const 0, 18, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (30, 55), .syncOneDir true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .const 2⟩], [32], none⟩),
  (some (31, 54), .syncOneDir false ⟨[⟨45, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩),
  (some (31, 55), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩, ⟨197, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 235, .zero, .const 0⟩, ⟨243, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨90, .zero, .x2 0, 236, .zero, .const 0⟩, ⟨244, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (30, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (30, 70), .syncOneDir true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (31, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (31, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (some (30, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨25, .zero, .x1 0, 117, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨25, .zero, .x1 0, 118, .zero, .const 0⟩], [], none⟩)])]),
  (some (30, 75), .syncOneDir true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (31, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (31, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨72, .zero, .x1 0, 213, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 214, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 215, .zero, .const 0⟩], [], none⟩)])]),
  (some (30, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (30, 83), .syncOneDir true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (31, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩)])]),
  (some (31, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨251, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩)])]),
  (some (30, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 18, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (30, 88), .syncOneDir true ⟨[⟨25, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩),
  (some (31, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (31, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 189, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 66, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨72, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨26, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨26, .zero, .x2 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨26, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (32, 33), .syncOneDir true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (33, 32), .syncOneDir false ⟨[⟨26, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨73, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨73, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨73, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])])
]
private def re_n2_13 : List RuleEntry2DFast := [
  (some (32, 44), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨36, .zero, .x2 0, 144, .zero, .const 0⟩, ⟨152, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨36, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨36, .zero, .x2 0, 145, .zero, .const 0⟩, ⟨153, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (32, 45), .syncOneDir true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (33, 44), .syncOneDir false ⟨[⟨36, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (33, 45), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨82, .zero, .x2 0, 237, .zero, .const 0⟩, ⟨245, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨82, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨82, .zero, .x2 0, 238, .zero, .const 0⟩, ⟨246, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨82, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨82, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨82, .zero, .x2 0, 239, .zero, .const 0⟩, ⟨247, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (32, 56), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨104, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 144, .zero, .const 0⟩, ⟨152, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨46, .zero, .x2 0, 145, .zero, .const 0⟩, ⟨153, .zero, .const 0, 19, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (32, 57), .syncOneDir true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (33, 56), .syncOneDir false ⟨[⟨46, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩),
  (some (33, 57), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨91, .zero, .x2 0, 238, .zero, .const 0⟩, ⟨246, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨91, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨91, .zero, .x2 0, 239, .zero, .const 0⟩, ⟨247, .zero, .const 0, 67, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (32, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (32, 71), .syncOneDir true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (33, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩)])]),
  (some (33, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨209, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩)])]),
  (some (32, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨26, .zero, .x1 0, 119, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 120, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 121, .zero, .const 0⟩], [], none⟩)])]),
  (some (32, 76), .syncOneDir true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (33, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (33, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨73, .zero, .x1 0, 216, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 217, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 218, .zero, .const 0⟩], [], none⟩)])]),
  (some (32, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩)])]),
  (some (32, 81), .syncOneDir true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (33, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (33, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨73, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨254, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩)])]),
  (some (32, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 96, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 19, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (32, 89), .syncOneDir true ⟨[⟨26, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (33, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩)])]),
  (some (33, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨73, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨275, .zero, .const 0, 67, .zero, .x1 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨27, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨27, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨27, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (34, 35), .syncOneDir true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (35, 34), .syncOneDir false ⟨[⟨27, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨74, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (34, 46), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨37, .zero, .x2 0, 146, .zero, .const 0⟩, ⟨154, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨37, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨37, .zero, .x2 0, 147, .zero, .const 0⟩, ⟨155, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨37, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨37, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨37, .zero, .x2 0, 148, .zero, .const 0⟩, ⟨156, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (34, 47), .syncOneDir true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (35, 46), .syncOneDir false ⟨[⟨37, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (35, 47), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨83, .zero, .x2 0, 240, .zero, .const 0⟩, ⟨248, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨83, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨83, .zero, .x2 0, 241, .zero, .const 0⟩, ⟨249, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩)])])
]
private def re_n2_14 : List RuleEntry2DFast := [
  (some (34, 58), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨47, .zero, .x2 0, 147, .zero, .const 0⟩, ⟨155, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨47, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨47, .zero, .x2 0, 148, .zero, .const 0⟩, ⟨156, .zero, .const 0, 20, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (34, 59), .syncOneDir true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (35, 58), .syncOneDir false ⟨[⟨47, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (35, 59), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 240, .zero, .const 0⟩, ⟨248, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨92, .zero, .x2 0, 241, .zero, .const 0⟩, ⟨249, .zero, .const 0, 68, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (34, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (34, 69), .syncOneDir true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (35, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (35, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (34, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨27, .zero, .x1 0, 122, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 123, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩)])]),
  (some (34, 77), .syncOneDir true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (35, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (35, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨74, .zero, .x1 0, 219, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨74, .zero, .x1 0, 220, .zero, .const 0⟩], [], none⟩)])]),
  (some (34, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨27, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (34, 82), .syncOneDir true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (35, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (35, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (34, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨27, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (34, 87), .syncOneDir true ⟨[⟨27, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (35, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (35, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 68, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨74, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨32, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨32, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨32, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (36, 37), .syncOneDir true ⟨[⟨32, .zero, .x1 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩),
  (some (37, 36), .syncOneDir false ⟨[⟨32, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨78, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (36, 48), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 165, .zero, .const 0⟩, ⟨173, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨42, .zero, .x2 0, 166, .zero, .const 0⟩, ⟨174, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨42, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨42, .zero, .x2 0, 167, .zero, .const 0⟩, ⟨175, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (36, 49), .syncOneDir true ⟨[⟨32, .zero, .x1 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩),
  (some (37, 48), .syncOneDir false ⟨[⟨42, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (37, 49), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 257, .zero, .const 0⟩, ⟨265, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨87, .zero, .x2 0, 258, .zero, .const 0⟩, ⟨266, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (36, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (36, 70), .syncOneDir true ⟨[⟨32, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (37, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (37, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_15 : List RuleEntry2DFast := [
  (some (36, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨32, .zero, .x1 0, 117, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 118, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (36, 75), .syncOneDir true ⟨[⟨32, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (37, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩)])]),
  (some (37, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨78, .zero, .x1 0, 214, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 215, .zero, .const 0⟩], [], none⟩)])]),
  (some (36, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨32, .zero, .x1 0, 141, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 142, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩)])]),
  (some (36, 83), .syncOneDir true ⟨[⟨32, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (37, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (37, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨78, .zero, .x1 0, 235, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨78, .zero, .x1 0, 236, .zero, .const 0⟩], [], none⟩)])]),
  (some (36, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨32, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (36, 88), .syncOneDir true ⟨[⟨32, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (37, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (37, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨78, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨33, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (38, 39), .syncOneDir true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (39, 38), .syncOneDir false ⟨[⟨33, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨79, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨79, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨79, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (38, 50), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 168, .zero, .const 0⟩, ⟨176, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨43, .zero, .x2 0, 169, .zero, .const 0⟩, ⟨177, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (38, 51), .syncOneDir true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (39, 50), .syncOneDir false ⟨[⟨43, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩),
  (some (39, 51), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨88, .zero, .x2 0, 260, .zero, .const 0⟩, ⟨267, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨88, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨88, .zero, .x2 0, 261, .zero, .const 0⟩, ⟨268, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (38, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (38, 71), .syncOneDir true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (39, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (39, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨209, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩)])]),
  (some (38, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨33, .zero, .x1 0, 120, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 121, .zero, .const 0⟩], [], none⟩)])]),
  (some (38, 76), .syncOneDir true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (39, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (39, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨79, .zero, .x1 0, 216, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 217, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 218, .zero, .const 0⟩], [], none⟩)])]),
  (some (38, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨33, .zero, .x1 0, 144, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨33, .zero, .x1 0, 145, .zero, .const 0⟩], [], none⟩)])]),
  (some (38, 81), .syncOneDir true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (39, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (39, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨79, .zero, .x1 0, 237, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 238, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨79, .zero, .x1 0, 239, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_16 : List RuleEntry2DFast := [
  (some (38, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (38, 89), .syncOneDir true ⟨[⟨33, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (39, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩)])]),
  (some (39, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨79, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨275, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨34, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨34, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨34, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (40, 41), .syncOneDir true ⟨[⟨34, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (41, 40), .syncOneDir false ⟨[⟨34, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨80, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨80, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨80, .zero, .x2 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (40, 52), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨44, .zero, .x2 0, 171, .zero, .const 0⟩, ⟨179, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨44, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨44, .zero, .x2 0, 172, .zero, .const 0⟩, ⟨180, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (40, 53), .syncOneDir true ⟨[⟨34, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (41, 52), .syncOneDir false ⟨[⟨44, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (41, 53), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 262, .zero, .const 0⟩, ⟨269, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨89, .zero, .x2 0, 263, .zero, .const 0⟩, ⟨270, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨89, .zero, .x2 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨89, .zero, .x2 0, 264, .zero, .const 0⟩, ⟨271, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (40, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩)])]),
  (some (40, 69), .syncOneDir true ⟨[⟨34, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (41, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (41, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨212, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩)])]),
  (some (40, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨34, .zero, .x1 0, 122, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 123, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩)])]),
  (some (40, 77), .syncOneDir true ⟨[⟨34, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (41, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (41, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨80, .zero, .x1 0, 219, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 220, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨234, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (40, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨34, .zero, .x1 0, 146, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 147, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨34, .zero, .x1 0, 148, .zero, .const 0⟩], [], none⟩)])]),
  (some (40, 82), .syncOneDir true ⟨[⟨34, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (41, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (41, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨80, .zero, .x1 0, 240, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 241, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 242, .zero, .const 0⟩], [], none⟩)])]),
  (some (40, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨34, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩)])]),
  (some (40, 87), .syncOneDir true ⟨[⟨34, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (41, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (41, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨80, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨278, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨35, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨35, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨35, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (42, 43), .syncOneDir true ⟨[⟨35, .zero, .x1 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩),
  (some (43, 42), .syncOneDir false ⟨[⟨35, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨81, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])])
]
private def re_n2_17 : List RuleEntry2DFast := [
  (some (42, 54), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 165, .zero, .const 0⟩, ⟨173, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨45, .zero, .x2 0, 166, .zero, .const 0⟩, ⟨174, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨45, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨45, .zero, .x2 0, 167, .zero, .const 0⟩, ⟨175, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (42, 55), .syncOneDir true ⟨[⟨35, .zero, .x1 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩),
  (some (43, 54), .syncOneDir false ⟨[⟨45, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (some (43, 55), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 257, .zero, .const 0⟩, ⟨265, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨90, .zero, .x2 0, 258, .zero, .const 0⟩, ⟨266, .zero, .const 0, 75, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (42, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (42, 70), .syncOneDir true ⟨[⟨35, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (43, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (43, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (some (42, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨35, .zero, .x1 0, 117, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 118, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (42, 75), .syncOneDir true ⟨[⟨35, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (43, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩)])]),
  (some (43, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨81, .zero, .x1 0, 214, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 215, .zero, .const 0⟩], [], none⟩)])]),
  (some (42, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨35, .zero, .x1 0, 141, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 142, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩)])]),
  (some (42, 83), .syncOneDir true ⟨[⟨35, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (43, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (43, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨81, .zero, .x1 0, 235, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨81, .zero, .x1 0, 236, .zero, .const 0⟩], [], none⟩)])]),
  (some (42, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨35, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (42, 88), .syncOneDir true ⟨[⟨35, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (43, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩)])]),
  (some (43, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 75, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨81, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨36, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (44, 45), .syncOneDir true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (45, 44), .syncOneDir false ⟨[⟨36, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨82, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨82, .zero, .x2 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨82, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (44, 56), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 168, .zero, .const 0⟩, ⟨176, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨46, .zero, .x2 0, 169, .zero, .const 0⟩, ⟨177, .zero, .const 0, 29, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩)])]),
  (some (44, 57), .syncOneDir true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .const 2⟩], [32], none⟩),
  (some (45, 56), .syncOneDir false ⟨[⟨46, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩),
  (some (45, 57), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨200, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩, ⟨198, .zero, .const 0, 75, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨91, .zero, .x2 0, 260, .zero, .const 0⟩, ⟨267, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨91, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨91, .zero, .x2 0, 261, .zero, .const 0⟩, ⟨268, .zero, .const 0, 76, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (44, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (44, 71), .syncOneDir true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (45, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (45, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨209, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩)])])
]
private def re_n2_18 : List RuleEntry2DFast := [
  (some (44, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨36, .zero, .x1 0, 120, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 121, .zero, .const 0⟩], [], none⟩)])]),
  (some (44, 76), .syncOneDir true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (45, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (45, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨82, .zero, .x1 0, 216, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 217, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 218, .zero, .const 0⟩], [], none⟩)])]),
  (some (44, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨36, .zero, .x1 0, 144, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨36, .zero, .x1 0, 145, .zero, .const 0⟩], [], none⟩)])]),
  (some (44, 81), .syncOneDir true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (45, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (45, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨82, .zero, .x1 0, 237, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 238, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨82, .zero, .x1 0, 239, .zero, .const 0⟩], [], none⟩)])]),
  (some (44, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 29, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (44, 89), .syncOneDir true ⟨[⟨36, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩),
  (some (45, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩)])]),
  (some (45, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 192, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨82, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨275, .zero, .const 0, 76, .zero, .x1 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨37, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨37, .zero, .x2 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨37, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (46, 47), .syncOneDir true ⟨[⟨37, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (47, 46), .syncOneDir false ⟨[⟨37, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨83, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨83, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨83, .zero, .x2 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (46, 58), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨107, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩, ⟨102, .zero, .const 0, 18, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨47, .zero, .x2 0, 171, .zero, .const 0⟩, ⟨179, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨47, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨47, .zero, .x2 0, 172, .zero, .const 0⟩, ⟨180, .zero, .const 0, 30, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (46, 59), .syncOneDir true ⟨[⟨37, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (47, 58), .syncOneDir false ⟨[⟨47, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (some (47, 59), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 262, .zero, .const 0⟩, ⟨269, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (0, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (1, 1, .syncChain false ⟨[⟨92, .zero, .x2 0, 263, .zero, .const 0⟩, ⟨270, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (1, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨92, .zero, .x2 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩), (2, 2, .syncChain false ⟨[⟨92, .zero, .x2 0, 264, .zero, .const 0⟩, ⟨271, .zero, .const 0, 77, .zero, .x1 0⟩], [32], none⟩)])]),
  (some (46, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩)])]),
  (some (46, 69), .syncOneDir true ⟨[⟨37, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (47, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (47, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨212, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩)])]),
  (some (46, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨37, .zero, .x1 0, 122, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 123, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩)])]),
  (some (46, 77), .syncOneDir true ⟨[⟨37, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (47, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (47, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨83, .zero, .x1 0, 219, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 220, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨234, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (46, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨37, .zero, .x1 0, 146, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 147, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨37, .zero, .x1 0, 148, .zero, .const 0⟩], [], none⟩)])]),
  (some (46, 82), .syncOneDir true ⟨[⟨37, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (47, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (47, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨83, .zero, .x1 0, 240, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 241, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 242, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_19 : List RuleEntry2DFast := [
  (some (46, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 99, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨37, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 30, .zero, .x1 0⟩], [], none⟩)])]),
  (some (46, 87), .syncOneDir true ⟨[⟨37, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (47, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .x1 0⟩], [], none⟩)])]),
  (some (47, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨83, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨278, .zero, .const 0, 77, .zero, .x1 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨42, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨42, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (48, 49), .syncOneDir true ⟨[⟨42, .zero, .x1 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩),
  (some (49, 48), .syncOneDir false ⟨[⟨42, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨87, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨87, .zero, .x2 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (48, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 38, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 38, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 38, .zero, .x1 0⟩], [], none⟩)])]),
  (some (48, 70), .syncOneDir true ⟨[⟨42, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (49, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (49, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 84, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 84, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨207, .zero, .const 0, 84, .zero, .x1 0⟩], [], none⟩)])]),
  (some (48, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨42, .zero, .x1 0, 117, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 118, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (48, 75), .syncOneDir true ⟨[⟨42, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (49, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (49, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨87, .zero, .x1 0, 214, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 215, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨230, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (48, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨42, .zero, .x1 0, 141, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 142, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩)])]),
  (some (48, 83), .syncOneDir true ⟨[⟨42, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (49, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (49, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨87, .zero, .x1 0, 235, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨87, .zero, .x1 0, 236, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨251, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (48, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨42, .zero, .x1 0, 165, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨42, .zero, .x1 0, 166, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨42, .zero, .x1 0, 167, .zero, .const 0⟩], [], none⟩)])]),
  (some (48, 88), .syncOneDir true ⟨[⟨42, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (49, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (49, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨87, .zero, .x1 0, 257, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨87, .zero, .x1 0, 258, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨87, .zero, .x1 0, 259, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨43, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨43, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (50, 51), .syncOneDir true ⟨[⟨43, .zero, .x1 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 49, .zero, .x2 0⟩], [32], none⟩),
  (some (51, 50), .syncOneDir false ⟨[⟨43, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨88, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨88, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (50, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩)])]),
  (some (50, 71), .syncOneDir true ⟨[⟨43, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (51, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (51, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 85, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨88, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨209, .zero, .const 0, 85, .zero, .x1 0⟩], [], none⟩)])])
]
private def re_n2_20 : List RuleEntry2DFast := [
  (some (50, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨43, .zero, .x1 0, 120, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 121, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (50, 76), .syncOneDir true ⟨[⟨43, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (51, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (51, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨88, .zero, .x1 0, 217, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨88, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨88, .zero, .x1 0, 218, .zero, .const 0⟩], [], none⟩)])]),
  (some (50, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨43, .zero, .x1 0, 144, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨43, .zero, .x1 0, 145, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (50, 81), .syncOneDir true ⟨[⟨43, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (51, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (51, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨88, .zero, .x1 0, 238, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨88, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨88, .zero, .x1 0, 239, .zero, .const 0⟩], [], none⟩)])]),
  (some (50, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨43, .zero, .x1 0, 168, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨43, .zero, .x1 0, 169, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨43, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩)])]),
  (some (50, 89), .syncOneDir true ⟨[⟨43, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (51, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩)])]),
  (some (51, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨88, .zero, .x1 0, 260, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨88, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨88, .zero, .x1 0, 261, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨44, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨44, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (52, 53), .syncOneDir true ⟨[⟨44, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (53, 52), .syncOneDir false ⟨[⟨44, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨89, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨89, .zero, .x2 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (52, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 40, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨44, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 40, .zero, .x1 0⟩], [], none⟩)])]),
  (some (52, 69), .syncOneDir true ⟨[⟨44, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (53, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (53, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 86, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 86, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨212, .zero, .const 0, 86, .zero, .x1 0⟩], [], none⟩)])]),
  (some (52, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨44, .zero, .x1 0, 123, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨44, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨44, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩)])]),
  (some (52, 77), .syncOneDir true ⟨[⟨44, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (53, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (53, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨89, .zero, .x1 0, 219, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 220, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨234, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (52, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨44, .zero, .x1 0, 147, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨44, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨44, .zero, .x1 0, 148, .zero, .const 0⟩], [], none⟩)])]),
  (some (52, 82), .syncOneDir true ⟨[⟨44, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (53, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (53, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨89, .zero, .x1 0, 240, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 241, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 242, .zero, .const 0⟩], [], none⟩)])]),
  (some (52, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨44, .zero, .x1 0, 171, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨44, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨44, .zero, .x1 0, 172, .zero, .const 0⟩], [], none⟩)])]),
  (some (52, 87), .syncOneDir true ⟨[⟨44, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (53, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (53, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨89, .zero, .x1 0, 262, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨89, .zero, .x1 0, 263, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨89, .zero, .x1 0, 264, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_21 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨45, .zero, .x2 0, 94, .zero, .const 0⟩, ⟨102, .zero, .const 0, 0, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨45, .zero, .x2 0, 95, .zero, .const 0⟩, ⟨103, .zero, .const 0, 38, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (54, 55), .syncOneDir true ⟨[⟨45, .zero, .x1 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩),
  (some (55, 54), .syncOneDir false ⟨[⟨45, .zero, .x2 0, 143, .zero, .const 0⟩, ⟨151, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨90, .zero, .x2 0, 190, .zero, .const 0⟩, ⟨198, .zero, .const 0, 48, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨90, .zero, .x2 0, 191, .zero, .const 0⟩, ⟨199, .zero, .const 0, 84, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (54, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 38, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 38, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 38, .zero, .x1 0⟩], [], none⟩)])]),
  (some (54, 70), .syncOneDir true ⟨[⟨45, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (55, 66), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨109, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨110, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨111, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (55, 70), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 84, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 84, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨205, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨206, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨207, .zero, .const 0, 84, .zero, .x1 0⟩], [], none⟩)])]),
  (some (54, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨45, .zero, .x1 0, 117, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 118, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (54, 75), .syncOneDir true ⟨[⟨45, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (55, 74), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨133, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨134, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩)])]),
  (some (55, 75), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨90, .zero, .x1 0, 214, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 215, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨228, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨229, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨230, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (54, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨45, .zero, .x1 0, 141, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 142, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩)])]),
  (some (54, 83), .syncOneDir true ⟨[⟨45, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (55, 79), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨157, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨158, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨159, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (55, 83), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨90, .zero, .x1 0, 235, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨90, .zero, .x1 0, 236, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨250, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨251, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩)])]),
  (some (54, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨45, .zero, .x1 0, 165, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 94, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨45, .zero, .x1 0, 166, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 95, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨45, .zero, .x1 0, 167, .zero, .const 0⟩], [], none⟩)])]),
  (some (54, 88), .syncOneDir true ⟨[⟨45, .zero, .x1 0, 143, .zero, .const 0⟩], [], none⟩),
  (some (55, 84), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨181, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨182, .zero, .const 0, 0, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨183, .zero, .const 0, 28, .zero, .x1 0⟩], [], none⟩)])]),
  (some (55, 88), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨90, .zero, .x1 0, 257, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 190, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨90, .zero, .x1 0, 258, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 191, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨272, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨273, .zero, .const 0, 48, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨90, .zero, .x1 0, 259, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨105, .zero, .const 0, 39, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨46, .zero, .x2 0, 97, .zero, .const 0⟩, ⟨103, .zero, .const 0, 28, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨46, .zero, .x2 0, 98, .zero, .const 0⟩, ⟨106, .zero, .const 0, 39, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (56, 57), .syncOneDir true ⟨[⟨46, .zero, .x1 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 49, .zero, .x2 0⟩], [32], none⟩),
  (some (57, 56), .syncOneDir false ⟨[⟨46, .zero, .x2 0, 170, .zero, .const 0⟩, ⟨178, .zero, .const 0, 49, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨91, .zero, .x1 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨91, .zero, .x2 0, 193, .zero, .const 0⟩, ⟨201, .zero, .const 0, 85, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (56, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .x1 0⟩], [], none⟩)])]),
  (some (56, 71), .syncOneDir true ⟨[⟨46, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (57, 67), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨112, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩], [], none⟩)])]),
  (some (57, 71), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 85, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨91, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨208, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨209, .zero, .const 0, 85, .zero, .x1 0⟩], [], none⟩)])]),
  (some (56, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨46, .zero, .x1 0, 120, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 121, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (56, 76), .syncOneDir true ⟨[⟨46, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (57, 72), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨135, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨136, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨137, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (57, 76), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨91, .zero, .x1 0, 217, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨91, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨231, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨232, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨91, .zero, .x1 0, 218, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_22 : List RuleEntry2DFast := [
  (some (56, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨46, .zero, .x1 0, 144, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨46, .zero, .x1 0, 145, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩)])]),
  (some (56, 81), .syncOneDir true ⟨[⟨46, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (57, 80), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨160, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨161, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩)])]),
  (some (57, 81), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨91, .zero, .x1 0, 238, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨91, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨252, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨253, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨91, .zero, .x1 0, 239, .zero, .const 0⟩], [], none⟩)])]),
  (some (56, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨46, .zero, .x1 0, 168, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 97, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨46, .zero, .x1 0, 169, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 98, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨46, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩)])]),
  (some (56, 89), .syncOneDir true ⟨[⟨46, .zero, .x1 0, 170, .zero, .const 0⟩], [], none⟩),
  (some (57, 85), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨184, .zero, .const 0, 1, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨185, .zero, .const 0, 1, .zero, .const 2⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨186, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩)])]),
  (some (57, 89), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨91, .zero, .x1 0, 260, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨91, .zero, .x1 0, 193, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨274, .zero, .const 0, 49, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨91, .zero, .x1 0, 261, .zero, .const 0⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨47, .zero, .x1 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x2 0⟩], [32], none⟩ ⟨[⟨47, .zero, .x2 0, 100, .zero, .const 0⟩, ⟨108, .zero, .const 0, 40, .zero, .x1 0⟩], [32], none⟩ [(0, .singletonSelf)])]),
  (some (58, 59), .syncOneDir true ⟨[⟨47, .zero, .x1 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x2 0⟩], [32], none⟩),
  (some (59, 58), .syncOneDir false ⟨[⟨47, .zero, .x2 0, 124, .zero, .const 0⟩, ⟨132, .zero, .const 0, 50, .zero, .x1 0⟩], [32], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .singletonSelf), (0, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (0, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x2 0⟩], [32], none⟩), (1, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨203, .zero, .const 0, 86, .zero, .x1 0⟩], [32], none⟩), (1, 1, .singletonSelf), (1, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x2 0⟩], [32], none⟩), (2, 0, .syncChain false ⟨[⟨92, .zero, .x2 0, 195, .zero, .const 0⟩, ⟨198, .zero, .const 0, 66, .zero, .x1 0⟩], [32], none⟩), (2, 1, .syncChain false ⟨[⟨92, .zero, .x2 0, 196, .zero, .const 0⟩, ⟨204, .zero, .const 0, 86, .zero, .x1 0⟩], [32], none⟩), (2, 2, .singletonSelf)])]),
  (some (58, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 40, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨47, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 40, .zero, .x1 0⟩], [], none⟩)])]),
  (some (58, 69), .syncOneDir true ⟨[⟨47, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (59, 68), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨115, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (59, 69), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 86, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 86, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨210, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨211, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨212, .zero, .const 0, 86, .zero, .x1 0⟩], [], none⟩)])]),
  (some (58, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨47, .zero, .x1 0, 123, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨47, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨47, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩)])]),
  (some (58, 77), .syncOneDir true ⟨[⟨47, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (59, 73), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨138, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨139, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨140, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (59, 77), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨92, .zero, .x1 0, 219, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 220, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨233, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨234, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩)])]),
  (some (58, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨47, .zero, .x1 0, 147, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨47, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨47, .zero, .x1 0, 148, .zero, .const 0⟩], [], none⟩)])]),
  (some (58, 82), .syncOneDir true ⟨[⟨47, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (59, 78), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨162, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨163, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨164, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (59, 82), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨92, .zero, .x1 0, 240, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 241, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨255, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨256, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 242, .zero, .const 0⟩], [], none⟩)])]),
  (some (58, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain true ⟨[⟨47, .zero, .x1 0, 171, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨47, .zero, .x1 0, 100, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨47, .zero, .x1 0, 172, .zero, .const 0⟩], [], none⟩)])]),
  (some (58, 87), .syncOneDir true ⟨[⟨47, .zero, .x1 0, 124, .zero, .const 0⟩], [], none⟩),
  (some (59, 86), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (0, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .const 1⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨187, .zero, .const 0, 2, .zero, .x1 (-1)⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨188, .zero, .const 0, 20, .zero, .const 2⟩], [], none⟩)])]),
  (some (59, 87), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨92, .zero, .x1 0, 262, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (0, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 195, .zero, .const 0⟩], [], none⟩), (1, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (1, 1, .syncChain true ⟨[⟨92, .zero, .x1 0, 263, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 196, .zero, .const 0⟩], [], none⟩), (2, 0, .syncChain false ⟨[⟨276, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨277, .zero, .const 0, 50, .zero, .x1 0⟩], [], none⟩), (2, 2, .syncChain true ⟨[⟨92, .zero, .x1 0, 264, .zero, .const 0⟩], [], none⟩)])]),
  (some (60, 96), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 1⟩, ⟨9, .zero, .const 1, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (60, 100), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (1, 2, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (2, 1, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (2, 2, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩)])]),
  (some (61, 97), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 1⟩, ⟨10, .zero, .const 1, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (61, 101), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (2, 0, .syncChain true ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩, ⟨41, .zero, .const 2, 291, .zero, .const 5⟩], [0], none⟩), (2, 1, .syncChain true ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩, ⟨41, .zero, .const 2, 291, .zero, .const 5⟩], [0], none⟩)])])
]
private def re_n2_23 : List RuleEntry2DFast := [
  (some (62, 98), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨290, .zero, .lin ⟨0, 0, 2, 1⟩, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨11, .zero, .const 1, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨290, .zero, .lin ⟨0, 0, 2, 1⟩, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (62, 99), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩), (1, 2, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩)])]),
  (some (63, 98), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩], [], none⟩),
  (some (63, 99), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨210, .zero, .const 0, 50, .zero, .const 1⟩, ⟨59, .zero, .const 1, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨210, .zero, .const 0, 50, .zero, .const 2⟩, ⟨59, .zero, .const 2, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨211, .zero, .const 0, 50, .zero, .const 2⟩, ⟨59, .zero, .const 2, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (64, 96), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩], [], none⟩),
  (some (64, 100), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨205, .zero, .const 0, 48, .zero, .const 1⟩, ⟨57, .zero, .const 1, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨205, .zero, .const 0, 48, .zero, .const 2⟩, ⟨57, .zero, .const 2, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨206, .zero, .const 0, 48, .zero, .const 2⟩, ⟨57, .zero, .const 2, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 191, .zero, .const 0⟩], [], none⟩)])]),
  (some (65, 97), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩], [], none⟩),
  (some (65, 101), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨303, .zero, .lin ⟨0, 0, 2, 1⟩, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨208, .zero, .const 0, 49, .zero, .const 1⟩, ⟨58, .zero, .const 1, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨303, .zero, .lin ⟨0, 0, 2, 1⟩, 193, .zero, .const 0⟩], [], none⟩)])]),
  (some (60, 102), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 1⟩, ⟨9, .zero, .const 1, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (60, 106), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (1, 2, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (2, 1, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (2, 2, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩)])]),
  (some (61, 103), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 1⟩, ⟨10, .zero, .const 1, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (61, 107), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (2, 0, .syncChain true ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩, ⟨41, .zero, .const 2, 291, .zero, .const 5⟩], [0], none⟩), (2, 1, .syncChain true ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩, ⟨41, .zero, .const 2, 291, .zero, .const 5⟩], [0], none⟩)])]),
  (some (62, 104), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨290, .zero, .lin ⟨0, 0, 2, 1⟩, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨11, .zero, .const 1, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨290, .zero, .lin ⟨0, 0, 2, 1⟩, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (62, 105), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩), (1, 2, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩)])]),
  (some (63, 104), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩], [], none⟩),
  (some (63, 105), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨210, .zero, .const 0, 50, .zero, .const 1⟩, ⟨59, .zero, .const 1, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨210, .zero, .const 0, 50, .zero, .const 2⟩, ⟨59, .zero, .const 2, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨211, .zero, .const 0, 50, .zero, .const 2⟩, ⟨59, .zero, .const 2, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (64, 102), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩], [], none⟩),
  (some (64, 106), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨205, .zero, .const 0, 48, .zero, .const 1⟩, ⟨57, .zero, .const 1, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨205, .zero, .const 0, 48, .zero, .const 2⟩, ⟨57, .zero, .const 2, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨206, .zero, .const 0, 48, .zero, .const 2⟩, ⟨57, .zero, .const 2, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 191, .zero, .const 0⟩], [], none⟩)])]),
  (some (65, 103), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩], [], none⟩),
  (some (65, 107), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨303, .zero, .lin ⟨0, 0, 2, 1⟩, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨208, .zero, .const 0, 49, .zero, .const 1⟩, ⟨58, .zero, .const 1, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨303, .zero, .lin ⟨0, 0, 2, 1⟩, 193, .zero, .const 0⟩], [], none⟩)])]),
  (some (60, 108), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 1⟩, ⟨9, .zero, .const 1, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 93, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 94, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩], [], none⟩)])]),
  (some (60, 112), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨109, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (1, 2, .syncChain true ⟨[⟨110, .zero, .const 0, 0, .zero, .const 2⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (2, 1, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (2, 2, .syncChain true ⟨[⟨111, .zero, .const 0, 28, .zero, .const 2⟩, ⟨31, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩)])]),
  (some (61, 109), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 96, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 1⟩, ⟨10, .zero, .const 1, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 97, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 94, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 95, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨289, .zero, .lin ⟨0, 0, 2, 0⟩, 98, .zero, .const 0⟩], [], none⟩)])]),
  (some (61, 113), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 2 [(0, 0, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨112, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨113, .zero, .const 0, 1, .zero, .const 2⟩, ⟨10, .zero, .const 2, 280, .zero, .const 4⟩], [0], none⟩), (2, 0, .syncChain true ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩, ⟨41, .zero, .const 2, 291, .zero, .const 5⟩], [0], none⟩), (2, 1, .syncChain true ⟨[⟨114, .zero, .const 0, 39, .zero, .const 2⟩, ⟨41, .zero, .const 2, 291, .zero, .const 5⟩], [0], none⟩)])]),
  (some (62, 110), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨290, .zero, .lin ⟨0, 0, 2, 1⟩, 99, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨11, .zero, .const 1, 281, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 94, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨290, .zero, .lin ⟨0, 0, 2, 1⟩, 100, .zero, .const 0⟩], [], none⟩)])]),
  (some (62, 111), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 3 [(0, 0, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 1, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .const 5⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨115, .zero, .const 0, 2, .zero, .const 1⟩, ⟨9, .zero, .const 2, 279, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩), (1, 1, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩), (1, 2, .syncChain true ⟨[⟨116, .zero, .const 0, 20, .zero, .const 2⟩, ⟨21, .zero, .const 2, 292, .zero, .const 4⟩], [0], none⟩)])]),
  (some (63, 110), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 2⟩, 95, .zero, .const 0⟩], [], none⟩),
  (some (63, 111), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 194, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨210, .zero, .const 0, 50, .zero, .const 1⟩, ⟨59, .zero, .const 1, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨210, .zero, .const 0, 50, .zero, .const 2⟩, ⟨59, .zero, .const 2, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 195, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨211, .zero, .const 0, 50, .zero, .const 2⟩, ⟨59, .zero, .const 2, 295, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨304, .zero, .lin ⟨0, 0, 2, 0⟩, 196, .zero, .const 0⟩], [], none⟩)])]),
  (some (64, 108), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 0⟩, 95, .zero, .const 0⟩], [], none⟩),
  (some (64, 112), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨205, .zero, .const 0, 48, .zero, .const 1⟩, ⟨57, .zero, .const 1, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (0, 2, .syncChain true ⟨[⟨205, .zero, .const 0, 48, .zero, .const 2⟩, ⟨57, .zero, .const 2, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (1, 2, .syncChain true ⟨[⟨206, .zero, .const 0, 48, .zero, .const 2⟩, ⟨57, .zero, .const 2, 293, .zero, .lin ⟨0, 0, 2, 0⟩⟩], [0], none⟩), (2, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 189, .zero, .const 0⟩], [], none⟩), (2, 1, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 190, .zero, .const 0⟩], [], none⟩), (2, 2, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 0⟩, 191, .zero, .const 0⟩], [], none⟩)])]),
  (some (65, 109), .syncOneDir false ⟨[⟨288, .zero, .lin ⟨0, 0, 2, 1⟩, 143, .zero, .const 0⟩], [], none⟩),
  (some (65, 113), .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .syncChain false ⟨[⟨303, .zero, .lin ⟨0, 0, 2, 1⟩, 192, .zero, .const 0⟩], [], none⟩), (0, 1, .syncChain true ⟨[⟨208, .zero, .const 0, 49, .zero, .const 1⟩, ⟨58, .zero, .const 1, 294, .zero, .lin ⟨0, 0, 2, 1⟩⟩], [0], none⟩), (1, 0, .syncChain false ⟨[⟨302, .zero, .lin ⟨0, 0, 2, 1⟩, 190, .zero, .const 0⟩], [], none⟩), (1, 1, .syncChain false ⟨[⟨303, .zero, .lin ⟨0, 0, 2, 1⟩, 193, .zero, .const 0⟩], [], none⟩)])])
]
private def re_n2_24 : List RuleEntry2DFast := [
  (some (90, 96), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 0⟩, 283, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .lin ⟨0, 3, 0, (-1)⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 0⟩, 283, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩)])]),
  (some (90, 100), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 0⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (91, 97), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 2⟩, 283, .zero, .lin ⟨0, 3, 0, 0⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩)])]),
  (some (91, 101), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (92, 98), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 2⟩, 283, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .lin ⟨0, 3, 0, 1⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 2⟩, 283, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩)])]),
  (some (92, 99), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 2⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (93, 98), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (93, 99), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 0⟩, 297, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 1⟩, 297, .zero, .lin ⟨0, 3, 0, (-1)⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 0⟩, 297, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩)])]),
  (some (94, 96), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (94, 100), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 1⟩, 297, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 2⟩, 297, .zero, .lin ⟨0, 3, 0, 0⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 1⟩, 297, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩)])]),
  (some (95, 97), .syncOneDir false ⟨[⟨284, .zero, .lin ⟨0, 0, 3, 1⟩, 285, .zero, .const 7⟩], [], none⟩),
  (some (95, 101), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 2⟩, 297, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 3⟩, 297, .zero, .lin ⟨0, 3, 0, 1⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 2⟩, 297, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (96, 100), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (97, 101), .syncOneDir true ⟨[⟨284, .zero, .lin ⟨0, 3, 0, 1⟩, 285, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false)])]),
  (some (98, 99), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (99, 98), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (100, 96), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (101, 97), .syncOneDir false ⟨[⟨284, .zero, .lin ⟨0, 0, 3, 1⟩, 285, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false)])]),
  (some (96, 102), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .lin ⟨0, 3, 0, 0⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨284, .zero, .lin ⟨0, 3, 0, 0⟩, 285, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩)])]),
  (some (96, 106), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (97, 103), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 2⟩, 283, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 2⟩, 283, .zero, .lin ⟨0, 3, 0, 1⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨284, .zero, .lin ⟨0, 3, 0, 1⟩, 285, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩)])]),
  (some (97, 107), .syncOneDir true ⟨[⟨284, .zero, .lin ⟨0, 3, 0, 1⟩, 285, .zero, .const 7⟩], [], none⟩),
  (some (98, 104), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 3⟩, 283, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .lin ⟨0, 3, 0, 2⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨284, .zero, .lin ⟨0, 3, 0, 2⟩, 285, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩)])]),
  (some (98, 105), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (99, 104), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (99, 105), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 1⟩, 297, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 1⟩, 297, .zero, .lin ⟨0, 3, 0, 0⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨298, .zero, .lin ⟨0, 3, 0, 0⟩, 299, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩)])])
]
private def re_n2_25 : List RuleEntry2DFast := [
  (some (100, 102), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (100, 106), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 2⟩, 297, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 2⟩, 297, .zero, .lin ⟨0, 3, 0, 1⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨298, .zero, .lin ⟨0, 3, 0, 1⟩, 299, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩)])]),
  (some (101, 103), .syncOneDir false ⟨[⟨286, .zero, .lin ⟨0, 0, 3, 1⟩, 287, .zero, .const 7⟩], [], none⟩),
  (some (101, 107), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 3⟩, 297, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 3⟩, 297, .zero, .lin ⟨0, 3, 0, 2⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨298, .zero, .lin ⟨0, 3, 0, 2⟩, 299, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (102, 106), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (103, 107), .syncOneDir true ⟨[⟨286, .zero, .lin ⟨0, 3, 0, 1⟩, 287, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false)])]),
  (some (104, 105), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (105, 104), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (106, 102), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (107, 103), .syncOneDir false ⟨[⟨286, .zero, .lin ⟨0, 0, 3, 1⟩, 287, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false)])]),
  (some (102, 108), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .lin ⟨0, 3, 0, 0⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨286, .zero, .lin ⟨0, 3, 0, 0⟩, 287, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩)])]),
  (some (102, 112), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (103, 109), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 2⟩, 283, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 2⟩, 283, .zero, .lin ⟨0, 3, 0, 1⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨286, .zero, .lin ⟨0, 3, 0, 1⟩, 287, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩)])]),
  (some (103, 113), .syncOneDir true ⟨[⟨286, .zero, .lin ⟨0, 3, 0, 1⟩, 287, .zero, .const 7⟩], [], none⟩),
  (some (104, 110), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 3⟩, 283, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩ ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .lin ⟨0, 3, 0, 2⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨286, .zero, .lin ⟨0, 3, 0, 2⟩, 287, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩)])]),
  (some (104, 111), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (105, 110), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (105, 111), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 1⟩, 297, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 1⟩, 297, .zero, .lin ⟨0, 3, 0, 0⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨300, .zero, .lin ⟨0, 3, 0, 0⟩, 301, .zero, .lin ⟨0, 0, 3, 0⟩⟩], [], none⟩)])]),
  (some (106, 108), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (106, 112), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 2⟩, 297, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 2⟩, 297, .zero, .lin ⟨0, 3, 0, 1⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨300, .zero, .lin ⟨0, 3, 0, 1⟩, 301, .zero, .lin ⟨0, 0, 3, 1⟩⟩], [], none⟩)])]),
  (some (107, 109), .syncOneDir false ⟨[⟨296, .zero, .const 0, 297, .zero, .lin ⟨0, 3, 0, 2⟩⟩], [], none⟩),
  (some (107, 113), .constOuterMatrix 1 1 [(0, 0, .innerSplit 0 0 ⟨[⟨296, .zero, .lin ⟨0, 3, 0, 3⟩, 297, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩ ⟨[⟨296, .zero, .lin ⟨0, 0, 3, 3⟩, 297, .zero, .lin ⟨0, 3, 0, 2⟩⟩], [], none⟩ [(0, .syncChain true ⟨[⟨300, .zero, .lin ⟨0, 3, 0, 2⟩, 301, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (108, 112), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (109, 113), .syncOneDir true ⟨[⟨296, .zero, .const 0, 297, .zero, .lin ⟨0, 0, 3, 2⟩⟩], [], none⟩)
]
private def re_n2_26 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false)])]),
  (some (110, 111), .syncOneDir true ⟨[⟨282, .zero, .lin ⟨0, 3, 0, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (some (111, 110), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 3⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (112, 108), .syncOneDir false ⟨[⟨282, .zero, .lin ⟨0, 0, 3, 1⟩, 283, .zero, .const 7⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 3 3 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (0, 2, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false), (1, 2, .exactDisj true false true), (2, 0, .exactDisj true false true), (2, 1, .exactDisj true false true), (2, 2, .exactDisj true false false)])]),
  (some (113, 109), .syncOneDir false ⟨[⟨296, .zero, .const 0, 297, .zero, .lin ⟨0, 3, 0, 2⟩⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .innerMatrix 2 2 [(0, 0, .exactDisj true false false), (0, 1, .exactDisj true false true), (1, 0, .exactDisj true false true), (1, 1, .exactDisj true false false)])]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (115, 118), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 117), .syncOneDir false ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (115, 119), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (115, 120), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 119), .syncOneDir false ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (116, 120), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (115, 125), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 126), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (115, 126), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 125), .syncOneDir false ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (115, 127), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (115, 128), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 127), .syncOneDir false ⟨[⟨317, .zero, .const 0, 318, .zero, .const 0⟩], [], none⟩),
  (some (116, 128), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (115, 133), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 134), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (115, 134), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 133), .syncOneDir false ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (115, 135), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (115, 136), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 135), .syncOneDir false ⟨[⟨325, .zero, .const 0, 326, .zero, .const 0⟩], [], none⟩),
  (some (116, 136), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_27 : List RuleEntry2DFast := [
  (some (115, 141), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 142), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (115, 142), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (115, 143), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (115, 144), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (116, 143), .syncOneDir false ⟨[⟨333, .zero, .const 0, 334, .zero, .const 0⟩], [], none⟩),
  (some (116, 144), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (117, 118), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 117), .syncOneDir false ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (117, 119), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (117, 120), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 119), .syncOneDir false ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (118, 120), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (117, 125), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 126), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (117, 126), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 125), .syncOneDir false ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (117, 127), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (117, 128), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 127), .syncOneDir false ⟨[⟨317, .zero, .const 0, 318, .zero, .const 0⟩], [], none⟩),
  (some (118, 128), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (117, 133), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 134), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (117, 134), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 133), .syncOneDir false ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (117, 135), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (117, 136), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_28 : List RuleEntry2DFast := [
  (some (118, 135), .syncOneDir false ⟨[⟨325, .zero, .const 0, 326, .zero, .const 0⟩], [], none⟩),
  (some (118, 136), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (117, 141), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 142), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (117, 142), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (117, 143), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (117, 144), .syncOneDir true ⟨[⟨305, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (118, 143), .syncOneDir false ⟨[⟨333, .zero, .const 0, 334, .zero, .const 0⟩], [], none⟩),
  (some (118, 144), .syncOneDir true ⟨[⟨335, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (119, 125), .syncOneDir true ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (119, 126), .syncOneDir true ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (120, 125), .syncOneDir false ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (120, 126), .syncOneDir true ⟨[⟨341, .zero, .const 0, 342, .zero, .const 0⟩], [], none⟩),
  (some (119, 133), .syncOneDir true ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (119, 134), .syncOneDir true ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (120, 133), .syncOneDir false ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (120, 134), .syncOneDir true ⟨[⟨341, .zero, .const 0, 342, .zero, .const 0⟩], [], none⟩),
  (some (119, 141), .syncOneDir true ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (119, 142), .syncOneDir true ⟨[⟨309, .zero, .const 0, 310, .zero, .const 0⟩], [], none⟩),
  (some (120, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (120, 142), .syncOneDir true ⟨[⟨341, .zero, .const 0, 342, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_29 : List RuleEntry2DFast := [
  (some (119, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (119, 153), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (120, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (120, 153), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (119, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (119, 155), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (120, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (120, 155), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (119, 158), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (119, 159), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (120, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (120, 159), .syncOneDir true ⟨[⟨341, .zero, .const 0, 393, .zero, .const 0⟩], [], none⟩),
  (some (119, 162), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (119, 163), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (120, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (120, 163), .syncOneDir true ⟨[⟨341, .zero, .const 0, 393, .zero, .const 0⟩], [], none⟩),
  (some (119, 166), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (119, 167), .syncOneDir true ⟨[⟨309, .zero, .const 0, 369, .zero, .const 0⟩], [], none⟩),
  (some (120, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (120, 167), .syncOneDir true ⟨[⟨341, .zero, .const 0, 393, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (121, 122), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 121), .syncOneDir false ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (121, 123), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (121, 124), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 123), .syncOneDir false ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (122, 124), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (121, 129), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 130), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (121, 130), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 129), .syncOneDir false ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_30 : List RuleEntry2DFast := [
  (some (121, 131), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (121, 132), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 131), .syncOneDir false ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩),
  (some (122, 132), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (121, 137), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 138), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (121, 138), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 137), .syncOneDir false ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (121, 139), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (121, 140), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 139), .syncOneDir false ⟨[⟨329, .zero, .const 0, 330, .zero, .const 0⟩], [], none⟩),
  (some (122, 140), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (121, 145), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 146), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (121, 148), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 147), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (121, 149), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (121, 150), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 149), .syncOneDir false ⟨[⟨337, .zero, .const 0, 338, .zero, .const 0⟩], [], none⟩),
  (some (122, 150), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (121, 146), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 145), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))])
]
private def re_n2_31 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (121, 147), .syncOneDir true ⟨[⟨307, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (122, 148), .syncOneDir true ⟨[⟨339, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (123, 129), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (123, 130), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (124, 129), .syncOneDir false ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (124, 130), .syncOneDir true ⟨[⟨345, .zero, .const 0, 346, .zero, .const 0⟩], [], none⟩),
  (some (123, 137), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (123, 138), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (124, 137), .syncOneDir false ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (124, 138), .syncOneDir true ⟨[⟨345, .zero, .const 0, 346, .zero, .const 0⟩], [], none⟩),
  (some (123, 145), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (123, 146), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (124, 145), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (124, 146), .syncOneDir true ⟨[⟨345, .zero, .const 0, 346, .zero, .const 0⟩], [], none⟩),
  (some (123, 147), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (123, 148), .syncOneDir true ⟨[⟨313, .zero, .const 0, 314, .zero, .const 0⟩], [], none⟩),
  (some (124, 147), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (124, 148), .syncOneDir true ⟨[⟨345, .zero, .const 0, 346, .zero, .const 0⟩], [], none⟩),
  (some (123, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (123, 157), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (124, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (124, 157), .syncOneDir false ⟨[⟨391, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (123, 160), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (123, 161), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (124, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (124, 161), .syncOneDir true ⟨[⟨345, .zero, .const 0, 396, .zero, .const 0⟩], [], none⟩),
  (some (123, 164), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (123, 165), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_32 : List RuleEntry2DFast := [
  (some (124, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (124, 165), .syncOneDir true ⟨[⟨345, .zero, .const 0, 396, .zero, .const 0⟩], [], none⟩),
  (some (123, 168), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (123, 169), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (124, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (124, 169), .syncOneDir true ⟨[⟨345, .zero, .const 0, 396, .zero, .const 0⟩], [], none⟩),
  (some (123, 170), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (123, 171), .syncOneDir true ⟨[⟨313, .zero, .const 0, 372, .zero, .const 0⟩], [], none⟩),
  (some (124, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (124, 171), .syncOneDir true ⟨[⟨345, .zero, .const 0, 396, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (125, 126), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (126, 125), .syncOneDir false ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (125, 127), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (125, 128), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (126, 127), .syncOneDir false ⟨[⟨317, .zero, .const 0, 318, .zero, .const 0⟩], [], none⟩),
  (some (126, 128), .syncOneDir true ⟨[⟨343, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (some (125, 133), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (126, 134), .syncOneDir true ⟨[⟨343, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (some (125, 134), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (126, 133), .syncOneDir false ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (125, 135), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (125, 136), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (126, 135), .syncOneDir false ⟨[⟨325, .zero, .const 0, 326, .zero, .const 0⟩], [], none⟩),
  (some (126, 136), .syncOneDir true ⟨[⟨343, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (some (125, 141), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (126, 142), .syncOneDir true ⟨[⟨343, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (some (125, 142), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (126, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (125, 143), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (125, 144), .syncOneDir true ⟨[⟨311, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_33 : List RuleEntry2DFast := [
  (some (126, 143), .syncOneDir false ⟨[⟨333, .zero, .const 0, 334, .zero, .const 0⟩], [], none⟩),
  (some (126, 144), .syncOneDir true ⟨[⟨343, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (127, 133), .syncOneDir true ⟨[⟨317, .zero, .const 0, 318, .zero, .const 0⟩], [], none⟩),
  (some (127, 134), .syncOneDir true ⟨[⟨317, .zero, .const 0, 318, .zero, .const 0⟩], [], none⟩),
  (some (128, 133), .syncOneDir false ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (128, 134), .syncOneDir true ⟨[⟨349, .zero, .const 0, 350, .zero, .const 0⟩], [], none⟩),
  (some (127, 141), .syncOneDir true ⟨[⟨317, .zero, .const 0, 318, .zero, .const 0⟩], [], none⟩),
  (some (127, 142), .syncOneDir true ⟨[⟨317, .zero, .const 0, 318, .zero, .const 0⟩], [], none⟩),
  (some (128, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (128, 142), .syncOneDir true ⟨[⟨349, .zero, .const 0, 350, .zero, .const 0⟩], [], none⟩),
  (some (127, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (127, 153), .syncOneDir true ⟨[⟨317, .zero, .const 0, 375, .zero, .const 0⟩], [], none⟩),
  (some (128, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (128, 153), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (127, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (127, 155), .syncOneDir true ⟨[⟨317, .zero, .const 0, 375, .zero, .const 0⟩], [], none⟩),
  (some (128, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (128, 155), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_34 : List RuleEntry2DFast := [
  (some (127, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (127, 159), .syncOneDir true ⟨[⟨317, .zero, .const 0, 375, .zero, .const 0⟩], [], none⟩),
  (some (128, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (128, 159), .syncOneDir false ⟨[⟨394, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (some (127, 162), .syncOneDir true ⟨[⟨317, .zero, .const 0, 375, .zero, .const 0⟩], [], none⟩),
  (some (127, 163), .syncOneDir true ⟨[⟨317, .zero, .const 0, 375, .zero, .const 0⟩], [], none⟩),
  (some (128, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (128, 163), .syncOneDir true ⟨[⟨349, .zero, .const 0, 399, .zero, .const 0⟩], [], none⟩),
  (some (127, 166), .syncOneDir true ⟨[⟨317, .zero, .const 0, 375, .zero, .const 0⟩], [], none⟩),
  (some (127, 167), .syncOneDir true ⟨[⟨317, .zero, .const 0, 375, .zero, .const 0⟩], [], none⟩),
  (some (128, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (128, 167), .syncOneDir true ⟨[⟨349, .zero, .const 0, 399, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (129, 130), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 129), .syncOneDir false ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (129, 131), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (129, 132), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 131), .syncOneDir false ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩),
  (some (130, 132), .syncOneDir true ⟨[⟨347, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (129, 137), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 138), .syncOneDir true ⟨[⟨347, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (129, 138), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 137), .syncOneDir false ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (129, 139), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (129, 140), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 139), .syncOneDir false ⟨[⟨329, .zero, .const 0, 330, .zero, .const 0⟩], [], none⟩),
  (some (130, 140), .syncOneDir true ⟨[⟨347, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (129, 145), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 146), .syncOneDir true ⟨[⟨347, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (129, 148), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 147), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_35 : List RuleEntry2DFast := [
  (some (129, 149), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (129, 150), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 149), .syncOneDir false ⟨[⟨337, .zero, .const 0, 338, .zero, .const 0⟩], [], none⟩),
  (some (130, 150), .syncOneDir true ⟨[⟨347, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (129, 146), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 145), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (129, 147), .syncOneDir true ⟨[⟨315, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (130, 148), .syncOneDir true ⟨[⟨347, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (131, 137), .syncOneDir true ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩),
  (some (131, 138), .syncOneDir true ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩),
  (some (132, 137), .syncOneDir false ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (132, 138), .syncOneDir true ⟨[⟨353, .zero, .const 0, 354, .zero, .const 0⟩], [], none⟩),
  (some (131, 145), .syncOneDir true ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩),
  (some (131, 146), .syncOneDir true ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩),
  (some (132, 145), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (132, 146), .syncOneDir true ⟨[⟨353, .zero, .const 0, 354, .zero, .const 0⟩], [], none⟩),
  (some (131, 147), .syncOneDir true ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩),
  (some (131, 148), .syncOneDir true ⟨[⟨321, .zero, .const 0, 322, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_36 : List RuleEntry2DFast := [
  (some (132, 147), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (132, 148), .syncOneDir true ⟨[⟨353, .zero, .const 0, 354, .zero, .const 0⟩], [], none⟩),
  (some (131, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (131, 157), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (132, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (132, 157), .syncOneDir false ⟨[⟨391, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (131, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (131, 161), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (132, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (132, 161), .syncOneDir false ⟨[⟨397, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (131, 164), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (131, 165), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (132, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (132, 165), .syncOneDir true ⟨[⟨353, .zero, .const 0, 402, .zero, .const 0⟩], [], none⟩),
  (some (131, 168), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (131, 169), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (132, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (132, 169), .syncOneDir true ⟨[⟨353, .zero, .const 0, 402, .zero, .const 0⟩], [], none⟩),
  (some (131, 170), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (131, 171), .syncOneDir true ⟨[⟨321, .zero, .const 0, 378, .zero, .const 0⟩], [], none⟩),
  (some (132, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (132, 171), .syncOneDir true ⟨[⟨353, .zero, .const 0, 402, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (133, 134), .syncOneDir true ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (134, 133), .syncOneDir false ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (133, 135), .syncOneDir true ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (133, 136), .syncOneDir true ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (134, 135), .syncOneDir false ⟨[⟨325, .zero, .const 0, 326, .zero, .const 0⟩], [], none⟩),
  (some (134, 136), .syncOneDir true ⟨[⟨351, .zero, .const 0, 352, .zero, .const 0⟩], [], none⟩),
  (some (133, 141), .syncOneDir true ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (134, 142), .syncOneDir true ⟨[⟨351, .zero, .const 0, 352, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_37 : List RuleEntry2DFast := [
  (some (133, 142), .syncOneDir true ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (134, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (133, 143), .syncOneDir true ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (133, 144), .syncOneDir true ⟨[⟨319, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (134, 143), .syncOneDir false ⟨[⟨333, .zero, .const 0, 334, .zero, .const 0⟩], [], none⟩),
  (some (134, 144), .syncOneDir true ⟨[⟨351, .zero, .const 0, 352, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (135, 141), .syncOneDir true ⟨[⟨325, .zero, .const 0, 326, .zero, .const 0⟩], [], none⟩),
  (some (135, 142), .syncOneDir true ⟨[⟨325, .zero, .const 0, 326, .zero, .const 0⟩], [], none⟩),
  (some (136, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (136, 142), .syncOneDir true ⟨[⟨357, .zero, .const 0, 358, .zero, .const 0⟩], [], none⟩),
  (some (135, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (135, 153), .syncOneDir true ⟨[⟨325, .zero, .const 0, 381, .zero, .const 0⟩], [], none⟩),
  (some (136, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (136, 153), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (135, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (135, 155), .syncOneDir true ⟨[⟨325, .zero, .const 0, 381, .zero, .const 0⟩], [], none⟩),
  (some (136, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (136, 155), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_38 : List RuleEntry2DFast := [
  (some (135, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (135, 159), .syncOneDir true ⟨[⟨325, .zero, .const 0, 381, .zero, .const 0⟩], [], none⟩),
  (some (136, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (136, 159), .syncOneDir false ⟨[⟨394, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (some (135, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (135, 163), .syncOneDir true ⟨[⟨325, .zero, .const 0, 381, .zero, .const 0⟩], [], none⟩),
  (some (136, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (136, 163), .syncOneDir false ⟨[⟨400, .zero, .const 0, 352, .zero, .const 0⟩], [], none⟩),
  (some (135, 166), .syncOneDir true ⟨[⟨325, .zero, .const 0, 381, .zero, .const 0⟩], [], none⟩),
  (some (135, 167), .syncOneDir true ⟨[⟨325, .zero, .const 0, 381, .zero, .const 0⟩], [], none⟩),
  (some (136, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (136, 167), .syncOneDir true ⟨[⟨357, .zero, .const 0, 405, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (137, 138), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (138, 137), .syncOneDir false ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (137, 139), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (137, 140), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (138, 139), .syncOneDir false ⟨[⟨329, .zero, .const 0, 330, .zero, .const 0⟩], [], none⟩),
  (some (138, 140), .syncOneDir true ⟨[⟨355, .zero, .const 0, 356, .zero, .const 0⟩], [], none⟩),
  (some (137, 145), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (138, 146), .syncOneDir true ⟨[⟨355, .zero, .const 0, 356, .zero, .const 0⟩], [], none⟩),
  (some (137, 148), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (138, 147), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (137, 149), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (137, 150), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (138, 149), .syncOneDir false ⟨[⟨337, .zero, .const 0, 338, .zero, .const 0⟩], [], none⟩),
  (some (138, 150), .syncOneDir true ⟨[⟨355, .zero, .const 0, 356, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (137, 146), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (138, 145), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_39 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (137, 147), .syncOneDir true ⟨[⟨323, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (138, 148), .syncOneDir true ⟨[⟨355, .zero, .const 0, 356, .zero, .const 0⟩], [], none⟩),
  (some (139, 145), .syncOneDir true ⟨[⟨329, .zero, .const 0, 330, .zero, .const 0⟩], [], none⟩),
  (some (139, 146), .syncOneDir true ⟨[⟨329, .zero, .const 0, 330, .zero, .const 0⟩], [], none⟩),
  (some (140, 145), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (140, 146), .syncOneDir true ⟨[⟨361, .zero, .const 0, 362, .zero, .const 0⟩], [], none⟩),
  (some (139, 147), .syncOneDir true ⟨[⟨329, .zero, .const 0, 330, .zero, .const 0⟩], [], none⟩),
  (some (139, 148), .syncOneDir true ⟨[⟨329, .zero, .const 0, 330, .zero, .const 0⟩], [], none⟩),
  (some (140, 147), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (140, 148), .syncOneDir true ⟨[⟨361, .zero, .const 0, 362, .zero, .const 0⟩], [], none⟩),
  (some (139, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (139, 157), .syncOneDir true ⟨[⟨329, .zero, .const 0, 384, .zero, .const 0⟩], [], none⟩),
  (some (140, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (140, 157), .syncOneDir false ⟨[⟨391, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (139, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (139, 161), .syncOneDir true ⟨[⟨329, .zero, .const 0, 384, .zero, .const 0⟩], [], none⟩),
  (some (140, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (140, 161), .syncOneDir false ⟨[⟨397, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (139, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (139, 165), .syncOneDir true ⟨[⟨329, .zero, .const 0, 384, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_40 : List RuleEntry2DFast := [
  (some (140, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (140, 165), .syncOneDir false ⟨[⟨403, .zero, .const 0, 356, .zero, .const 0⟩], [], none⟩),
  (some (139, 168), .syncOneDir true ⟨[⟨329, .zero, .const 0, 384, .zero, .const 0⟩], [], none⟩),
  (some (139, 169), .syncOneDir true ⟨[⟨329, .zero, .const 0, 384, .zero, .const 0⟩], [], none⟩),
  (some (140, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (140, 169), .syncOneDir true ⟨[⟨361, .zero, .const 0, 407, .zero, .const 0⟩], [], none⟩),
  (some (139, 170), .syncOneDir true ⟨[⟨329, .zero, .const 0, 384, .zero, .const 0⟩], [], none⟩),
  (some (139, 171), .syncOneDir true ⟨[⟨329, .zero, .const 0, 384, .zero, .const 0⟩], [], none⟩),
  (some (140, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (140, 171), .syncOneDir true ⟨[⟨361, .zero, .const 0, 407, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (141, 142), .syncOneDir true ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (142, 141), .syncOneDir false ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (141, 143), .syncOneDir true ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (141, 144), .syncOneDir true ⟨[⟨327, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (142, 143), .syncOneDir false ⟨[⟨333, .zero, .const 0, 334, .zero, .const 0⟩], [], none⟩),
  (some (142, 144), .syncOneDir true ⟨[⟨359, .zero, .const 0, 360, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))])
]
private def re_n2_41 : List RuleEntry2DFast := [
  (some (143, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (143, 153), .syncOneDir true ⟨[⟨333, .zero, .const 0, 387, .zero, .const 0⟩], [], none⟩),
  (some (144, 152), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (144, 153), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (143, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (143, 155), .syncOneDir true ⟨[⟨333, .zero, .const 0, 387, .zero, .const 0⟩], [], none⟩),
  (some (144, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 306, .zero, .const 0⟩], [], none⟩),
  (some (144, 155), .syncOneDir false ⟨[⟨388, .zero, .const 0, 336, .zero, .const 0⟩], [], none⟩),
  (some (143, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (143, 159), .syncOneDir true ⟨[⟨333, .zero, .const 0, 387, .zero, .const 0⟩], [], none⟩),
  (some (144, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 312, .zero, .const 0⟩], [], none⟩),
  (some (144, 159), .syncOneDir false ⟨[⟨394, .zero, .const 0, 344, .zero, .const 0⟩], [], none⟩),
  (some (143, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (143, 163), .syncOneDir true ⟨[⟨333, .zero, .const 0, 387, .zero, .const 0⟩], [], none⟩),
  (some (144, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 320, .zero, .const 0⟩], [], none⟩),
  (some (144, 163), .syncOneDir false ⟨[⟨400, .zero, .const 0, 352, .zero, .const 0⟩], [], none⟩),
  (some (143, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (143, 167), .syncOneDir true ⟨[⟨333, .zero, .const 0, 387, .zero, .const 0⟩], [], none⟩),
  (some (144, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 328, .zero, .const 0⟩], [], none⟩),
  (some (144, 167), .syncOneDir false ⟨[⟨406, .zero, .const 0, 360, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (145, 148), .syncOneDir true ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (146, 147), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (145, 149), .syncOneDir true ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (145, 150), .syncOneDir true ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (146, 149), .syncOneDir false ⟨[⟨337, .zero, .const 0, 338, .zero, .const 0⟩], [], none⟩),
  (some (146, 150), .syncOneDir true ⟨[⟨363, .zero, .const 0, 364, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (145, 146), .syncOneDir true ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (146, 145), .syncOneDir false ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_42 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (147, 149), .syncOneDir true ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (147, 150), .syncOneDir true ⟨[⟨331, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (148, 149), .syncOneDir false ⟨[⟨337, .zero, .const 0, 338, .zero, .const 0⟩], [], none⟩),
  (some (148, 150), .syncOneDir true ⟨[⟨363, .zero, .const 0, 364, .zero, .const 0⟩], [], none⟩),
  (some (149, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (149, 157), .syncOneDir true ⟨[⟨337, .zero, .const 0, 390, .zero, .const 0⟩], [], none⟩),
  (some (150, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 308, .zero, .const 0⟩], [], none⟩),
  (some (150, 157), .syncOneDir false ⟨[⟨391, .zero, .const 0, 340, .zero, .const 0⟩], [], none⟩),
  (some (149, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (149, 161), .syncOneDir true ⟨[⟨337, .zero, .const 0, 390, .zero, .const 0⟩], [], none⟩),
  (some (150, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 316, .zero, .const 0⟩], [], none⟩),
  (some (150, 161), .syncOneDir false ⟨[⟨397, .zero, .const 0, 348, .zero, .const 0⟩], [], none⟩),
  (some (149, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (149, 165), .syncOneDir true ⟨[⟨337, .zero, .const 0, 390, .zero, .const 0⟩], [], none⟩),
  (some (150, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 324, .zero, .const 0⟩], [], none⟩),
  (some (150, 165), .syncOneDir false ⟨[⟨403, .zero, .const 0, 356, .zero, .const 0⟩], [], none⟩),
  (some (149, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (149, 169), .syncOneDir true ⟨[⟨337, .zero, .const 0, 390, .zero, .const 0⟩], [], none⟩),
  (some (150, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (150, 169), .syncOneDir false ⟨[⟨408, .zero, .const 0, 364, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_43 : List RuleEntry2DFast := [
  (some (149, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (149, 171), .syncOneDir true ⟨[⟨337, .zero, .const 0, 390, .zero, .const 0⟩], [], none⟩),
  (some (150, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 332, .zero, .const 0⟩], [], none⟩),
  (some (150, 171), .syncOneDir false ⟨[⟨408, .zero, .const 0, 364, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (152, 155), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (153, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (152, 158), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (153, 159), .syncOneDir true ⟨[⟨388, .zero, .const 0, 389, .zero, .const 0⟩], [], none⟩),
  (some (152, 159), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (153, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (152, 162), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (153, 163), .syncOneDir true ⟨[⟨388, .zero, .const 0, 389, .zero, .const 0⟩], [], none⟩),
  (some (152, 163), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (153, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 377, .zero, .const 0⟩], [], none⟩),
  (some (152, 166), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (153, 167), .syncOneDir true ⟨[⟨388, .zero, .const 0, 389, .zero, .const 0⟩], [], none⟩),
  (some (152, 167), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (153, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 383, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (154, 155), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (155, 154), .syncOneDir false ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (154, 158), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (155, 159), .syncOneDir true ⟨[⟨388, .zero, .const 0, 389, .zero, .const 0⟩], [], none⟩),
  (some (154, 159), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (155, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (154, 162), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (155, 163), .syncOneDir true ⟨[⟨388, .zero, .const 0, 389, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_44 : List RuleEntry2DFast := [
  (some (154, 163), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (155, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 377, .zero, .const 0⟩], [], none⟩),
  (some (154, 166), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (155, 167), .syncOneDir true ⟨[⟨388, .zero, .const 0, 389, .zero, .const 0⟩], [], none⟩),
  (some (154, 167), .syncOneDir true ⟨[⟨365, .zero, .const 0, 366, .zero, .const 0⟩], [], none⟩),
  (some (155, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 383, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (156, 157), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 156), .syncOneDir false ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (156, 160), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 161), .syncOneDir true ⟨[⟨391, .zero, .const 0, 392, .zero, .const 0⟩], [], none⟩),
  (some (156, 161), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (156, 164), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 165), .syncOneDir true ⟨[⟨391, .zero, .const 0, 392, .zero, .const 0⟩], [], none⟩),
  (some (156, 165), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (156, 168), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 169), .syncOneDir true ⟨[⟨391, .zero, .const 0, 392, .zero, .const 0⟩], [], none⟩),
  (some (156, 171), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩)
]
private def re_n2_45 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (156, 169), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (156, 170), .syncOneDir true ⟨[⟨367, .zero, .const 0, 368, .zero, .const 0⟩], [], none⟩),
  (some (157, 171), .syncOneDir true ⟨[⟨391, .zero, .const 0, 392, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (158, 159), .syncOneDir true ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (159, 158), .syncOneDir false ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (158, 162), .syncOneDir true ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (159, 163), .syncOneDir true ⟨[⟨394, .zero, .const 0, 395, .zero, .const 0⟩], [], none⟩),
  (some (158, 163), .syncOneDir true ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (159, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 377, .zero, .const 0⟩], [], none⟩),
  (some (158, 166), .syncOneDir true ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (159, 167), .syncOneDir true ⟨[⟨394, .zero, .const 0, 395, .zero, .const 0⟩], [], none⟩),
  (some (158, 167), .syncOneDir true ⟨[⟨370, .zero, .const 0, 371, .zero, .const 0⟩], [], none⟩),
  (some (159, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 383, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))])
]
private def re_n2_46 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (160, 161), .syncOneDir true ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (161, 160), .syncOneDir false ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (160, 164), .syncOneDir true ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (161, 165), .syncOneDir true ⟨[⟨397, .zero, .const 0, 398, .zero, .const 0⟩], [], none⟩),
  (some (160, 165), .syncOneDir true ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (161, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (160, 168), .syncOneDir true ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (161, 169), .syncOneDir true ⟨[⟨397, .zero, .const 0, 398, .zero, .const 0⟩], [], none⟩),
  (some (160, 171), .syncOneDir true ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (161, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (160, 169), .syncOneDir true ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (161, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))])
]
private def re_n2_47 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (160, 170), .syncOneDir true ⟨[⟨373, .zero, .const 0, 374, .zero, .const 0⟩], [], none⟩),
  (some (161, 171), .syncOneDir true ⟨[⟨397, .zero, .const 0, 398, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (162, 163), .syncOneDir true ⟨[⟨376, .zero, .const 0, 377, .zero, .const 0⟩], [], none⟩),
  (some (163, 162), .syncOneDir false ⟨[⟨376, .zero, .const 0, 377, .zero, .const 0⟩], [], none⟩),
  (some (162, 166), .syncOneDir true ⟨[⟨376, .zero, .const 0, 377, .zero, .const 0⟩], [], none⟩),
  (some (163, 167), .syncOneDir true ⟨[⟨400, .zero, .const 0, 401, .zero, .const 0⟩], [], none⟩),
  (some (162, 167), .syncOneDir true ⟨[⟨376, .zero, .const 0, 377, .zero, .const 0⟩], [], none⟩),
  (some (163, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 383, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))])
]
private def re_n2_48 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (164, 165), .syncOneDir true ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (165, 164), .syncOneDir false ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (164, 168), .syncOneDir true ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (165, 169), .syncOneDir true ⟨[⟨403, .zero, .const 0, 404, .zero, .const 0⟩], [], none⟩),
  (some (164, 171), .syncOneDir true ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (165, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (164, 169), .syncOneDir true ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (165, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (164, 170), .syncOneDir true ⟨[⟨379, .zero, .const 0, 380, .zero, .const 0⟩], [], none⟩),
  (some (165, 171), .syncOneDir true ⟨[⟨403, .zero, .const 0, 404, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (166, 167), .syncOneDir true ⟨[⟨382, .zero, .const 0, 383, .zero, .const 0⟩], [], none⟩),
  (some (167, 166), .syncOneDir false ⟨[⟨382, .zero, .const 0, 383, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))])
]
private def re_n2_49 : List RuleEntry2DFast := [
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (168, 171), .syncOneDir true ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (some (169, 170), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (some (168, 169), .syncOneDir true ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (some (169, 168), .syncOneDir false ⟨[⟨385, .zero, .const 0, 386, .zero, .const 0⟩], [], none⟩),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))]),
  (none, .constOuterMatrix 1 1 [(0, 0, .eq (.exactDisj true false false))])
]
private def rb_n2_0 : List (List (List Nat)) := [
  [[0, 131076, 525248, 656324, 1050656, 1181736, 1050688, 1181768, 1050720, 1181800, 1050752, 1181832, 1575072, 1706152],
 [],
 [],
 [],
 [262144, 393220, 787392, 918468, 1312800, 1443880, 1312832, 1443912, 1312864, 1443944, 1312896, 1443976, 1837216,
  1968296],
 []],
  [[],
 [2097185, 2228261, 2622401, 2753477, 3147810, 3278890, 3147842, 3278922, 3147874, 3278954, 3147906, 3278986, 3672226,
  3803306],
 [],
 [],
 [],
 [2359329, 2490405, 2884545, 3015621, 3409954, 3541034, 3409986, 3541066, 3410018, 3541098, 3410050, 3541130, 3934370,
  4065450]],
  [[],
 [],
 [4194370, 4325443, 4719554, 4850627, 5244964, 5376038, 5244996, 5376070, 5245028, 5376102, 5245060, 5376134, 5769380,
  5900454],
 [4456514, 4587587, 4981698, 5112771, 5507108, 5638182, 5507140, 5638214, 5507172, 5638246, 5507204, 5638278, 6031524,
  6162598],
 [],
 []],
  [[6291552, 6422628, 6816736, 6947812, 6816768, 6947844, 7342272, 7473352, 7342304, 7473384, 7342336, 7473416, 7342368,
  7473448, 7866688, 7997768, 7866720, 7997800, 7866752, 7997832, 7866784, 7997864, 7866816, 7997896, 8391136, 8522216],
 [],
 [],
 [],
 [6553696, 6684772, 7078880, 7209956, 7078912, 7209988, 7604416, 7735496, 7604448, 7735528, 7604480, 7735560, 7604512,
  7735592, 8128832, 8259912, 8128864, 8259944, 8128896, 8259976, 8128928, 8260008, 8128960, 8260040, 8653280, 8784360],
 []],
  [[],
 [8913025, 9044101, 9438177, 9569253, 9438209, 9569285, 9963714, 10094794, 9963746, 10094826, 9963778, 10094858,
  9963810, 10094890, 10488130, 10619210, 10488162, 10619242, 10488194, 10619274, 10488226, 10619306, 10488258, 10619338,
  11012578, 11143658],
 [],
 [],
 [],
 [9175169, 9306245, 9700321, 9831397, 9700353, 9831429, 10225858, 10356938, 10225890, 10356970, 10225922, 10357002,
  10225954, 10357034, 10750274, 10881354, 10750306, 10881386, 10750338, 10881418, 10750370, 10881450, 10750402,
  10881482, 11274722, 11405802]],
  [[],
 [],
 [11534498, 11665571, 12059618, 12190691, 12059650, 12190723, 12585156, 12716230, 12585188, 12716262, 12585220,
  12716294, 12585252, 12716326, 13109572, 13240646, 13109604, 13240678, 13109636, 13240710, 13109668, 13240742,
  13109700, 13240774, 13634020, 13765094],
 [11796642, 11927715, 12321762, 12452835, 12321794, 12452867, 12847300, 12978374, 12847332, 12978406, 12847364,
  12978438, 12847396, 12978470, 13371716, 13502790, 13371748, 13502822, 13371780, 13502854, 13371812, 13502886,
  13371844, 13502918, 13896164, 14027238],
 [],
 []],
  [[14155968, 14287044, 14680450, 14811523, 15204929, 15336005, 15729408, 15860484, 16253984, 16385060, 16254048,
  16385124, 16254112, 16385188, 16254176, 16385252, 16778530, 16909603, 16778594, 16909667, 16778658, 16909731,
  16778722, 16909795, 17303073, 17434149, 17303137, 17434213, 17303201, 17434277, 17303265, 17434341, 17827616,
  17958692, 17827680, 17958756, 17827744, 17958820, 17827808, 17958884],
 [],
 [],
 [],
 [14418112, 14549188, 14942594, 15073667, 15467073, 15598149, 15991552, 16122628, 16516128, 16647204, 16516192,
  16647268, 16516256, 16647332, 16516320, 16647396, 17040674, 17171747, 17040738, 17171811, 17040802, 17171875,
  17040866, 17171939, 17565217, 17696293, 17565281, 17696357, 17565345, 17696421, 17565409, 17696485, 18089760,
  18220836, 18089824, 18220900, 18089888, 18220964, 18089952, 18221028],
 []],
  [[],
 [18350305, 18481381, 18874784, 19005860, 19399266, 19530339, 19923745, 20054821, 20448289, 20579365, 20448353,
  20579429, 20448417, 20579493, 20448481, 20579557, 20972832, 21103908, 20972896, 21103972, 20972960, 21104036,
  20973024, 21104100, 21497378, 21628451, 21497442, 21628515, 21497506, 21628579, 21497570, 21628643, 22021921,
  22152997, 22021985, 22153061, 22022049, 22153125, 22022113, 22153189],
 [],
 [],
 [],
 [18612449, 18743525, 19136928, 19268004, 19661410, 19792483, 20185889, 20316965, 20710433, 20841509, 20710497,
  20841573, 20710561, 20841637, 20710625, 20841701, 21234976, 21366052, 21235040, 21366116, 21235104, 21366180,
  21235168, 21366244, 21759522, 21890595, 21759586, 21890659, 21759650, 21890723, 21759714, 21890787, 22284065,
  22415141, 22284129, 22415205, 22284193, 22415269, 22284257, 22415333]],
  [[],
 [],
 [22544642, 22675715, 23069121, 23200197, 23593600, 23724676, 24118082, 24249155, 24642594, 24773667, 24642658,
  24773731, 24642722, 24773795, 24642786, 24773859, 25167137, 25298213, 25167201, 25298277, 25167265, 25298341,
  25167329, 25298405, 25691680, 25822756, 25691744, 25822820, 25691808, 25822884, 25691872, 25822948, 26216226,
  26347299, 26216290, 26347363, 26216354, 26347427, 26216418, 26347491],
 [22806786, 22937859, 23331265, 23462341, 23855744, 23986820, 24380226, 24511299, 24904738, 25035811, 24904802,
  25035875, 24904866, 25035939, 24904930, 25036003, 25429281, 25560357, 25429345, 25560421, 25429409, 25560485,
  25429473, 25560549, 25953824, 26084900, 25953888, 26084964, 25953952, 26085028, 25954016, 26085092, 26478370,
  26609443, 26478434, 26609507, 26478498, 26609571, 26478562, 26609635],
 [],
 []],
  [[26738976, 26870052, 27263458, 27394531, 27787937, 27919013, 28312416, 28443492, 28836928, 28968004, 28836992,
  28968068, 28837056, 28968132, 28837120, 28968196, 29361474, 29492547, 29361538, 29492611, 29361602, 29492675,
  29361666, 29492739, 29886017, 30017093, 29886081, 30017157, 29886145, 30017221, 29886209, 30017285, 30410560,
  30541636, 30410624, 30541700, 30410688, 30541764, 30410752, 30541828],
 [],
 [],
 [],
 [27001120, 27132196, 27525602, 27656675, 28050081, 28181157, 28574560, 28705636, 29099072, 29230148, 29099136,
  29230212, 29099200, 29230276, 29099264, 29230340, 29623618, 29754691, 29623682, 29754755, 29623746, 29754819,
  29623810, 29754883, 30148161, 30279237, 30148225, 30279301, 30148289, 30279365, 30148353, 30279429, 30672704,
  30803780, 30672768, 30803844, 30672832, 30803908, 30672896, 30803972],
 []],
  [[],
 [30933313, 31064389, 31457792, 31588868, 31982274, 32113347, 32506753, 32637829, 33031233, 33162309, 33031297,
  33162373, 33031361, 33162437, 33031425, 33162501, 33555776, 33686852, 33555840, 33686916, 33555904, 33686980,
  33555968, 33687044, 34080322, 34211395, 34080386, 34211459, 34080450, 34211523, 34080514, 34211587, 34604865,
  34735941, 34604929, 34736005, 34604993, 34736069, 34605057, 34736133],
 [],
 [],
 [],
 [31195457, 31326533, 31719936, 31851012, 32244418, 32375491, 32768897, 32899973, 33293377, 33424453, 33293441,
  33424517, 33293505, 33424581, 33293569, 33424645, 33817920, 33948996, 33817984, 33949060, 33818048, 33949124,
  33818112, 33949188, 34342466, 34473539, 34342530, 34473603, 34342594, 34473667, 34342658, 34473731, 34867009,
  34998085, 34867073, 34998149, 34867137, 34998213, 34867201, 34998277]],
  [[],
 [],
 [35127650, 35258723, 35652129, 35783205, 36176608, 36307684, 36701090, 36832163, 37225538, 37356611, 37225602,
  37356675, 37225666, 37356739, 37225730, 37356803, 37750081, 37881157, 37750145, 37881221, 37750209, 37881285,
  37750273, 37881349, 38274624, 38405700, 38274688, 38405764, 38274752, 38405828, 38274816, 38405892, 38799170,
  38930243, 38799234, 38930307, 38799298, 38930371, 38799362, 38930435],
 [35389794, 35520867, 35914273, 36045349, 36438752, 36569828, 36963234, 37094307, 37487682, 37618755, 37487746,
  37618819, 37487810, 37618883, 37487874, 37618947, 38012225, 38143301, 38012289, 38143365, 38012353, 38143429,
  38012417, 38143493, 38536768, 38667844, 38536832, 38667908, 38536896, 38667972, 38536960, 38668036, 39061314,
  39192387, 39061378, 39192451, 39061442, 39192515, 39061506, 39192579],
 [],
 []],
  [[],
 [],
 [39321986, 39453059, 39846465, 39977541, 40370944, 40502020, 40895520, 41026596, 40895584, 41026660, 40895648,
  41026724, 40895712, 41026788, 41420066, 41551139, 41420130, 41551203, 41420194, 41551267, 41420258, 41551331,
  41944609, 42075685, 41944673, 42075749, 41944737, 42075813, 41944801, 42075877, 42469152, 42600228, 42469216,
  42600292, 42469280, 42600356, 42469344, 42600420],
 [39584130, 39715203, 40108609, 40239685, 40633088, 40764164, 41157664, 41288740, 41157728, 41288804, 41157792,
  41288868, 41157856, 41288932, 41682210, 41813283, 41682274, 41813347, 41682338, 41813411, 41682402, 41813475,
  42206753, 42337829, 42206817, 42337893, 42206881, 42337957, 42206945, 42338021, 42731296, 42862372, 42731360,
  42862436, 42731424, 42862500, 42731488, 42862564],
 [],
 []],
  [[42992032, 43123108, 43516514, 43647587, 44040993, 44172069, 44565537, 44696613, 44565601, 44696677, 44565665,
  44696741, 44565729, 44696805, 45090080, 45221156, 45090144, 45221220, 45090208, 45221284, 45090272, 45221348,
  45614626, 45745699, 45614690, 45745763, 45614754, 45745827, 45614818, 45745891, 46139169, 46270245, 46139233,
  46270309, 46139297, 46270373, 46139361, 46270437],
 [],
 [],
 [],
 [43254176, 43385252, 43778658, 43909731, 44303137, 44434213, 44827681, 44958757, 44827745, 44958821, 44827809,
  44958885, 44827873, 44958949, 45352224, 45483300, 45352288, 45483364, 45352352, 45483428, 45352416, 45483492,
  45876770, 46007843, 45876834, 46007907, 45876898, 46007971, 45876962, 46008035, 46401313, 46532389, 46401377,
  46532453, 46401441, 46532517, 46401505, 46532581],
 []],
  [[],
 [46662081, 46793157, 47186560, 47317636, 47711042, 47842115, 48235554, 48366627, 48235618, 48366691, 48235682,
  48366755, 48235746, 48366819, 48760097, 48891173, 48760161, 48891237, 48760225, 48891301, 48760289, 48891365,
  49284640, 49415716, 49284704, 49415780, 49284768, 49415844, 49284832, 49415908, 49809186, 49940259, 49809250,
  49940323, 49809314, 49940387, 49809378, 49940451],
 [],
 [],
 [],
 [46924225, 47055301, 47448704, 47579780, 47973186, 48104259, 48497698, 48628771, 48497762, 48628835, 48497826,
  48628899, 48497890, 48628963, 49022241, 49153317, 49022305, 49153381, 49022369, 49153445, 49022433, 49153509,
  49546784, 49677860, 49546848, 49677924, 49546912, 49677988, 49546976, 49678052, 50071330, 50202403, 50071394,
  50202467, 50071458, 50202531, 50071522, 50202595]],
  [[],
 [],
 [50332130, 50463203, 50856609, 50987685, 51381088, 51512164, 51905600, 52036676, 51905664, 52036740, 51905728,
  52036804, 51905792, 52036868, 52430146, 52561219, 52430210, 52561283, 52430274, 52561347, 52430338, 52561411,
  52954689, 53085765, 52954753, 53085829, 52954817, 53085893, 52954881, 53085957, 53479232, 53610308, 53479296,
  53610372, 53479360, 53610436, 53479424, 53610500],
 [50594274, 50725347, 51118753, 51249829, 51643232, 51774308, 52167744, 52298820, 52167808, 52298884, 52167872,
  52298948, 52167936, 52299012, 52692290, 52823363, 52692354, 52823427, 52692418, 52823491, 52692482, 52823555,
  53216833, 53347909, 53216897, 53347973, 53216961, 53348037, 53217025, 53348101, 53741376, 53872452, 53741440,
  53872516, 53741504, 53872580, 53741568, 53872644],
 [],
 []],
  [[54002176, 54133252, 54526658, 54657731, 55051137, 55182213, 55575617, 55706693, 55575681, 55706757, 55575745,
  55706821, 55575809, 55706885, 56100160, 56231236, 56100224, 56231300, 56100288, 56231364, 56100352, 56231428,
  56624706, 56755779, 56624770, 56755843, 56624834, 56755907, 56624898, 56755971, 57149249, 57280325, 57149313,
  57280389, 57149377, 57280453, 57149441, 57280517],
 [],
 [],
 [],
 [54264320, 54395396, 54788802, 54919875, 55313281, 55444357, 55837761, 55968837, 55837825, 55968901, 55837889,
  55968965, 55837953, 55969029, 56362304, 56493380, 56362368, 56493444, 56362432, 56493508, 56362496, 56493572,
  56886850, 57017923, 56886914, 57017987, 56886978, 57018051, 56887042, 57018115, 57411393, 57542469, 57411457,
  57542533, 57411521, 57542597, 57411585, 57542661],
 []],
  [[],
 [57672225, 57803301, 58196704, 58327780, 58721186, 58852259, 59245634, 59376707, 59245698, 59376771, 59245762,
  59376835, 59245826, 59376899, 59770177, 59901253, 59770241, 59901317, 59770305, 59901381, 59770369, 59901445,
  60294720, 60425796, 60294784, 60425860, 60294848, 60425924, 60294912, 60425988, 60819266, 60950339, 60819330,
  60950403, 60819394, 60950467, 60819458, 60950531],
 [],
 [],
 [],
 [57934369, 58065445, 58458848, 58589924, 58983330, 59114403, 59507778, 59638851, 59507842, 59638915, 59507906,
  59638979, 59507970, 59639043, 60032321, 60163397, 60032385, 60163461, 60032449, 60163525, 60032513, 60163589,
  60556864, 60687940, 60556928, 60688004, 60556992, 60688068, 60557056, 60688132, 61081410, 61212483, 61081474,
  61212547, 61081538, 61212611, 61081602, 61212675]],
  [[],
 [61342273, 61473349, 61866752, 61997828, 62391328, 62522404, 62391392, 62522468, 62391456, 62522532, 62391520,
  62522596, 62915874, 63046947, 62915938, 63047011, 62916002, 63047075, 62916066, 63047139, 63440417, 63571493,
  63440481, 63571557, 63440545, 63571621, 63440609, 63571685, 63964960, 64096036, 63965024, 64096100, 63965088,
  64096164, 63965152, 64096228],
 [],
 [],
 [],
 [61604417, 61735493, 62128896, 62259972, 62653472, 62784548, 62653536, 62784612, 62653600, 62784676, 62653664,
  62784740, 63178018, 63309091, 63178082, 63309155, 63178146, 63309219, 63178210, 63309283, 63702561, 63833637,
  63702625, 63833701, 63702689, 63833765, 63702753, 63833829, 64227104, 64358180, 64227168, 64358244, 64227232,
  64358308, 64227296, 64358372]],
  [[],
 [],
 [64488034, 64619107, 65012513, 65143589, 65537057, 65668133, 65537121, 65668197, 65537185, 65668261, 65537249,
  65668325, 66061600, 66192676, 66061664, 66192740, 66061728, 66192804, 66061792, 66192868, 66586146, 66717219,
  66586210, 66717283, 66586274, 66717347, 66586338, 66717411, 67110689, 67241765, 67110753, 67241829, 67110817,
  67241893, 67110881, 67241957],
 [64750178, 64881251, 65274657, 65405733, 65799201, 65930277, 65799265, 65930341, 65799329, 65930405, 65799393,
  65930469, 66323744, 66454820, 66323808, 66454884, 66323872, 66454948, 66323936, 66455012, 66848290, 66979363,
  66848354, 66979427, 66848418, 66979491, 66848482, 66979555, 67372833, 67503909, 67372897, 67503973, 67372961,
  67504037, 67373025, 67504101],
 [],
 []],
  [[67633792, 67764868, 68158274, 68289347, 68682786, 68813859, 68682850, 68813923, 68682914, 68813987, 68682978,
  68814051, 69207329, 69338405, 69207393, 69338469, 69207457, 69338533, 69207521, 69338597, 69731872, 69862948,
  69731936, 69863012, 69732000, 69863076, 69732064, 69863140, 70256418, 70387491, 70256482, 70387555, 70256546,
  70387619, 70256610, 70387683],
 [],
 [],
 [],
 [67895936, 68027012, 68420418, 68551491, 68944930, 69076003, 68944994, 69076067, 68945058, 69076131, 68945122,
  69076195, 69469473, 69600549, 69469537, 69600613, 69469601, 69600677, 69469665, 69600741, 69994016, 70125092,
  69994080, 70125156, 69994144, 70125220, 69994208, 70125284, 70518562, 70649635, 70518626, 70649699, 70518690,
  70649763, 70518754, 70649827],
 []],
  [[],
 [70779553, 70910629, 71304032, 71435108, 71828544, 71959620, 71828608, 71959684, 71828672, 71959748, 71828736,
  71959812, 72353090, 72484163, 72353154, 72484227, 72353218, 72484291, 72353282, 72484355, 72877633, 73008709,
  72877697, 73008773, 72877761, 73008837, 72877825, 73008901, 73402176, 73533252, 73402240, 73533316, 73402304,
  73533380, 73402368, 73533444],
 [],
 [],
 [],
 [71041697, 71172773, 71566176, 71697252, 72090688, 72221764, 72090752, 72221828, 72090816, 72221892, 72090880,
  72221956, 72615234, 72746307, 72615298, 72746371, 72615362, 72746435, 72615426, 72746499, 73139777, 73270853,
  73139841, 73270917, 73139905, 73270981, 73139969, 73271045, 73664320, 73795396, 73664384, 73795460, 73664448,
  73795524, 73664512, 73795588]],
  [[],
 [],
 [73925314, 74056387, 74449793, 74580869, 74974273, 75105349, 74974337, 75105413, 74974401, 75105477, 74974465,
  75105541, 75498816, 75629892, 75498880, 75629956, 75498944, 75630020, 75499008, 75630084, 76023362, 76154435,
  76023426, 76154499, 76023490, 76154563, 76023554, 76154627, 76547905, 76678981, 76547969, 76679045, 76548033,
  76679109, 76548097, 76679173],
 [74187458, 74318531, 74711937, 74843013, 75236417, 75367493, 75236481, 75367557, 75236545, 75367621, 75236609,
  75367685, 75760960, 75892036, 75761024, 75892100, 75761088, 75892164, 75761152, 75892228, 76285506, 76416579,
  76285570, 76416643, 76285634, 76416707, 76285698, 76416771, 76810049, 76941125, 76810113, 76941189, 76810177,
  76941253, 76810241, 76941317],
 [],
 []],
  [[77071072, 77202148, 77595554, 77726627, 78120002, 78251075, 78120066, 78251139, 78120130, 78251203, 78120194,
  78251267, 78644545, 78775621, 78644609, 78775685, 78644673, 78775749, 78644737, 78775813, 79169088, 79300164,
  79169152, 79300228, 79169216, 79300292, 79169280, 79300356, 79693634, 79824707, 79693698, 79824771, 79693762,
  79824835, 79693826, 79824899],
 [],
 [],
 [],
 [77333216, 77464292, 77857698, 77988771, 78382146, 78513219, 78382210, 78513283, 78382274, 78513347, 78382338,
  78513411, 78906689, 79037765, 78906753, 79037829, 78906817, 79037893, 78906881, 79037957, 79431232, 79562308,
  79431296, 79562372, 79431360, 79562436, 79431424, 79562500, 79955778, 80086851, 79955842, 80086915, 79955906,
  80086979, 79955970, 80087043],
 []],
  [[80216832, 80347908, 80741408, 80872484, 80741472, 80872548, 80741536, 80872612, 80741600, 80872676, 81265954,
  81397027, 81266018, 81397091, 81266082, 81397155, 81266146, 81397219, 81790497, 81921573, 81790561, 81921637,
  81790625, 81921701, 81790689, 81921765, 82315040, 82446116, 82315104, 82446180, 82315168, 82446244, 82315232,
  82446308],
 [],
 [],
 [],
 [80478976, 80610052, 81003552, 81134628, 81003616, 81134692, 81003680, 81134756, 81003744, 81134820, 81528098,
  81659171, 81528162, 81659235, 81528226, 81659299, 81528290, 81659363, 82052641, 82183717, 82052705, 82183781,
  82052769, 82183845, 82052833, 82183909, 82577184, 82708260, 82577248, 82708324, 82577312, 82708388, 82577376,
  82708452],
 []],
  [[],
 [82838305, 82969381, 83362849, 83493925, 83362913, 83493989, 83362977, 83494053, 83363041, 83494117, 83887392,
  84018468, 83887456, 84018532, 83887520, 84018596, 83887584, 84018660, 84411938, 84543011, 84412002, 84543075,
  84412066, 84543139, 84412130, 84543203, 84936481, 85067557, 84936545, 85067621, 84936609, 85067685, 84936673,
  85067749],
 [],
 [],
 [],
 [83100449, 83231525, 83624993, 83756069, 83625057, 83756133, 83625121, 83756197, 83625185, 83756261, 84149536,
  84280612, 84149600, 84280676, 84149664, 84280740, 84149728, 84280804, 84674082, 84805155, 84674146, 84805219,
  84674210, 84805283, 84674274, 84805347, 85198625, 85329701, 85198689, 85329765, 85198753, 85329829, 85198817,
  85329893]],
  [[],
 [],
 [85459778, 85590851, 85984290, 86115363, 85984354, 86115427, 85984418, 86115491, 85984482, 86115555, 86508833,
  86639909, 86508897, 86639973, 86508961, 86640037, 86509025, 86640101, 87033376, 87164452, 87033440, 87164516,
  87033504, 87164580, 87033568, 87164644, 87557922, 87688995, 87557986, 87689059, 87558050, 87689123, 87558114,
  87689187],
 [85721922, 85852995, 86246434, 86377507, 86246498, 86377571, 86246562, 86377635, 86246626, 86377699, 86770977,
  86902053, 86771041, 86902117, 86771105, 86902181, 86771169, 86902245, 87295520, 87426596, 87295584, 87426660,
  87295648, 87426724, 87295712, 87426788, 87820066, 87951139, 87820130, 87951203, 87820194, 87951267, 87820258,
  87951331],
 [],
 []],
  [[88081248, 88212324, 88605760, 88736836, 88605824, 88736900, 88605888, 88736964, 88605952, 88737028, 89130306,
  89261379, 89130370, 89261443, 89130434, 89261507, 89130498, 89261571, 89654849, 89785925, 89654913, 89785989,
  89654977, 89786053, 89655041, 89786117, 90179392, 90310468, 90179456, 90310532, 90179520, 90310596, 90179584,
  90310660],
 [],
 [],
 [],
 [88343392, 88474468, 88867904, 88998980, 88867968, 88999044, 88868032, 88999108, 88868096, 88999172, 89392450,
  89523523, 89392514, 89523587, 89392578, 89523651, 89392642, 89523715, 89916993, 90048069, 89917057, 90048133,
  89917121, 90048197, 89917185, 90048261, 90441536, 90572612, 90441600, 90572676, 90441664, 90572740, 90441728,
  90572804],
 []],
  [[],
 [90702721, 90833797, 91227201, 91358277, 91227265, 91358341, 91227329, 91358405, 91227393, 91358469, 91751744,
  91882820, 91751808, 91882884, 91751872, 91882948, 91751936, 91883012, 92276290, 92407363, 92276354, 92407427,
  92276418, 92407491, 92276482, 92407555, 92800833, 92931909, 92800897, 92931973, 92800961, 92932037, 92801025,
  92932101],
 [],
 [],
 [],
 [90964865, 91095941, 91489345, 91620421, 91489409, 91620485, 91489473, 91620549, 91489537, 91620613, 92013888,
  92144964, 92013952, 92145028, 92014016, 92145092, 92014080, 92145156, 92538434, 92669507, 92538498, 92669571,
  92538562, 92669635, 92538626, 92669699, 93062977, 93194053, 93063041, 93194117, 93063105, 93194181, 93063169,
  93194245]],
  [[],
 [],
 [93324194, 93455267, 93848642, 93979715, 93848706, 93979779, 93848770, 93979843, 93848834, 93979907, 94373185,
  94504261, 94373249, 94504325, 94373313, 94504389, 94373377, 94504453, 94897728, 95028804, 94897792, 95028868,
  94897856, 95028932, 94897920, 95028996, 95422274, 95553347, 95422338, 95553411, 95422402, 95553475, 95422466,
  95553539],
 [93586338, 93717411, 94110786, 94241859, 94110850, 94241923, 94110914, 94241987, 94110978, 94242051, 94635329,
  94766405, 94635393, 94766469, 94635457, 94766533, 94635521, 94766597, 95159872, 95290948, 95159936, 95291012,
  95160000, 95291076, 95160064, 95291140, 95684418, 95815491, 95684482, 95815555, 95684546, 95815619, 95684610,
  95815683],
 [],
 []],
  [[95946912, 96077992],
 [96209058, 96340138],
 [96471204, 96602278],
 [96733348, 96864422],
 [96995488, 97126568],
 [97257634, 97388714]],
  [[97519936, 97651016],
 [97782082, 97913162],
 [98044228, 98175302],
 [98306372, 98437446],
 [98568512, 98699592],
 [98830658, 98961738]],
  [[99092960, 99224040],
 [99355106, 99486186],
 [99617252, 99748326],
 [99879396, 100010470],
 [100141536, 100272616],
 [100403682, 100534762]],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []],
  [[], [], [], [], [], []]
]
private def rb_n2_1 : List (List (List Nat)) := [
  [[], [], [], [], [], []],
  [[100665504, 100796584],
 [],
 [100927650, 101058730],
 [],
 [101189796, 101320870],
 [],
 [101451940, 101583014],
 [],
 [101714080, 101845160],
 [],
 [101976226, 102107306],
 []],
  [[100665504, 100796584],
 [],
 [100927650, 101058730],
 [],
 [101189796, 101320870],
 [],
 [101451940, 101583014],
 [],
 [101714080, 101845160],
 [],
 [101976226, 102107306],
 []],
  [[100665504, 100796584],
 [],
 [100927650, 101058730],
 [],
 [101189796, 101320870],
 [],
 [101451940, 101583014],
 [],
 [101714080, 101845160],
 [],
 [101976226, 102107306],
 []],
  [[100665504, 100796584],
 [],
 [100927650, 101058730],
 [],
 [101189796, 101320870],
 [],
 [101451940, 101583014],
 [],
 [101714080, 101845160],
 [],
 [101976226, 102107306],
 []],
  [[102238368, 102369448],
 [],
 [102500514, 102631594],
 [],
 [102762660, 102893734],
 [],
 [103024804, 103155878],
 [],
 [103286944, 103418024],
 [],
 [103549090, 103680170],
 []],
  [[103811392, 103942472],
 [],
 [104073538, 104204618],
 [],
 [104335684, 104466758],
 [],
 [104597828, 104728902],
 [],
 [104859968, 104991048],
 [],
 [105122114, 105253194],
 []],
  [[103811392, 103942472],
 [],
 [104073538, 104204618],
 [],
 [104335684, 104466758],
 [],
 [104597828, 104728902],
 [],
 [104859968, 104991048],
 [],
 [105122114, 105253194],
 []],
  [[103811392, 103942472],
 [],
 [104073538, 104204618],
 [],
 [104335684, 104466758],
 [],
 [104597828, 104728902],
 [],
 [104859968, 104991048],
 [],
 [105122114, 105253194],
 []],
  [[103811392, 103942472],
 [],
 [104073538, 104204618],
 [],
 [104335684, 104466758],
 [],
 [104597828, 104728902],
 [],
 [104859968, 104991048],
 [],
 [105122114, 105253194],
 []],
  [[105384256, 105515336],
 [],
 [105646402, 105777482],
 [],
 [105908548, 106039622],
 [],
 [106170692, 106301766],
 [],
 [106432832, 106563912],
 [],
 [106694978, 106826058],
 []],
  [[106957280, 107088360],
 [],
 [107219426, 107350506],
 [],
 [107481572, 107612646],
 [],
 [107743716, 107874790],
 [],
 [108005856, 108136936],
 [],
 [108268002, 108399082],
 []],
  [[106957280, 107088360],
 [],
 [107219426, 107350506],
 [],
 [107481572, 107612646],
 [],
 [107743716, 107874790],
 [],
 [108005856, 108136936],
 [],
 [108268002, 108399082],
 []],
  [[106957280, 107088360],
 [],
 [107219426, 107350506],
 [],
 [107481572, 107612646],
 [],
 [107743716, 107874790],
 [],
 [108005856, 108136936],
 [],
 [108268002, 108399082],
 []],
  [[106957280, 107088360],
 [],
 [107219426, 107350506],
 [],
 [107481572, 107612646],
 [],
 [107743716, 107874790],
 [],
 [108005856, 108136936],
 [],
 [108268002, 108399082],
 []],
  [[108530144, 108661224],
 [],
 [108792290, 108923370],
 [],
 [109054436, 109185510],
 [],
 [109316580, 109447654],
 [],
 [109578720, 109709800],
 [],
 [109840866, 109971946],
 []],
  [[]],
  [[110103072, 110365441, 110627616, 110758689, 111152224, 111414593, 111676768, 111807841, 112201376, 112463745,
  112725920, 112856993, 113250528, 113512897, 113775072, 113906145],
 [110234145, 110496512, 110889760, 111020833, 111283297, 111545664, 111938912, 112069985, 112332449, 112594816,
  112988064, 113119137, 113381601, 113643968, 114037216, 114168289]],
  [[114297408, 110365409, 110627616, 110758689, 111152256, 111414561, 111676768, 111807841, 112201408, 112463713,
  112725920, 112856993, 113250560, 113512865, 113775072, 113906145],
 [114428481, 110496480, 110889760, 111020833, 111283329, 111545632, 111938912, 112069985, 112332481, 112594784,
  112988064, 113119137, 113381633, 113643936, 114037216, 114168289]],
  [[114559584, 114821825, 115084064, 115215137, 115608736, 115870977, 116133216, 116264289, 116657888, 116920129,
  117182368, 117313441, 117707040, 117969281, 118231520, 118362593],
 [114690657, 114952896, 115346208, 115477281, 115739809, 116002048, 116395360, 116526433, 116788961, 117051200,
  117444512, 117575585, 117838113, 118100352, 118493664, 118624737]],
  [[118753920, 114821793, 115084064, 115215137, 115608768, 115870945, 116133216, 116264289, 116657920, 116920097,
  117182368, 117313441, 117707072, 117969249, 118231520, 118362593],
 [118884993, 114952864, 115346208, 115477281, 115739841, 116002016, 116395360, 116526433, 116788993, 117051168,
  117444512, 117575585, 117838145, 118100320, 118493664, 118624737]],
  [[119016096, 115084064, 115215137, 115870913, 115608800, 116133216, 116264289, 116920065, 116657952, 117182368,
  117313441, 117969217, 117707104, 118231520, 118362593],
 [119147169, 115346208, 115477281, 116001984, 115739873, 116395360, 116526433, 117051136, 116789025, 117444512,
  117575585, 118100288, 117838177, 118493664, 118624737]],
  [[119278272, 115084064, 115215137, 115870881, 115608832, 116133216, 116264289, 116920033, 116657984, 117182368,
  117313441, 117969185, 117707136, 118231520, 118362593],
 [119409345, 115346208, 115477281, 116001952, 115739905, 116395360, 116526433, 117051104, 116789057, 117444512,
  117575585, 118100256, 117838209, 118493664, 118624737]],
  [[119540448, 115084064, 115215137, 115870849, 115608864, 116133216, 116264289, 116920001, 116658016, 117182368,
  117313441, 117969153, 117707168, 118231520, 118362593],
 [119671521, 115346208, 115477281, 116001920, 115739937, 116395360, 116526433, 117051072, 116789089, 117444512,
  117575585, 118100224, 117838241, 118493664, 118624737]],
  [[119802624, 115084064, 115215137, 115870817, 115608896, 116133216, 116264289, 116919969, 116658048, 117182368,
  117313441, 117969121, 117707200, 118231520, 118362593],
 [119933697, 115346208, 115477281, 116001888, 115739969, 116395360, 116526433, 117051040, 116789121, 117444512,
  117575585, 118100192, 117838273, 118493664, 118624737]],
  [[120065120, 120196193, 120065152, 120196225, 120065184, 120196257, 120065216, 120196289, 120065248, 120196321,
  120065280, 120196353, 120065312, 120196385, 120065344, 120196417, 120589984, 120721057, 120590016, 120721089,
  120590048, 120721121, 120590080, 120721153, 120590112, 120721185, 120590144, 120721217, 120590176, 120721249,
  120590208, 120721281, 121114848, 121245921, 121114880, 121245953, 121114912, 121245985, 121114944, 121246017,
  121114976, 121246049, 121115008, 121246081, 121115040, 121246113, 121115072, 121246145, 121639744, 121770817,
  121639776, 121770849, 122164096, 122295169, 122164128, 122295201, 122164160, 122295233, 122164192, 122295265,
  122164224, 122295297, 122164256, 122295329, 122688832, 122819905, 122688864, 122819937, 122688896, 122819969,
  122688928, 122820001, 122688960, 122820033, 122688992, 122820065, 122689024, 122820097, 122689056, 122820129,
  123213632, 123344705, 123213664, 123344737, 123213696, 123344769, 123213728, 123344801, 123213760, 123344833,
  123213792, 123344865, 123213824, 123344897, 123213856, 123344929, 123738432, 123869505, 123738464, 123869537,
  123738496, 123869569, 123738528, 123869601, 123738560, 123869633, 123738592, 123869665, 123738624, 123869697,
  123738656, 123869729],
 [120327264, 120458337, 120327296, 120458369, 120327328, 120458401, 120327360, 120458433, 120327392, 120458465,
  120327424, 120458497, 120327456, 120458529, 120327488, 120458561, 120852128, 120983201, 120852160, 120983233,
  120852192, 120983265, 120852224, 120983297, 120852256, 120983329, 120852288, 120983361, 120852320, 120983393,
  120852352, 120983425, 121376992, 121508065, 121377024, 121508097, 121377056, 121508129, 121377088, 121508161,
  121377120, 121508193, 121377152, 121508225, 121377184, 121508257, 121377216, 121508289, 121901888, 122032961,
  121901920, 122032993, 122426240, 122557313, 122426272, 122557345, 122426304, 122557377, 122426336, 122557409,
  122426368, 122557441, 122426400, 122557473, 122950976, 123082049, 122951008, 123082081, 122951040, 123082113,
  122951072, 123082145, 122951104, 123082177, 122951136, 123082209, 122951168, 123082241, 122951200, 123082273,
  123475776, 123606849, 123475808, 123606881, 123475840, 123606913, 123475872, 123606945, 123475904, 123606977,
  123475936, 123607009, 123475968, 123607041, 123476000, 123607073, 124000576, 124131649, 124000608, 124131681,
  124000640, 124131713, 124000672, 124131745, 124000704, 124131777, 124000736, 124131809, 124000768, 124131841,
  124000800, 124131873]],
  [[124259136, 124521505, 124783680, 124914753, 125308288, 125570657, 125832832, 125963905, 126357440, 126619809,
  126881984, 127013057, 127406592, 127668961, 127931136, 128062209],
 [124390209, 124652576, 125045824, 125176897, 125439361, 125701728, 126094976, 126226049, 126488513, 126750880,
  127144128, 127275201, 127537665, 127800032, 128193280, 128324353]],
  [[128453472, 124521473, 124783680, 124914753, 125308320, 125570625, 125832832, 125963905, 126357472, 126619777,
  126881984, 127013057, 127406624, 128717505, 127931136, 128062209],
 [128584545, 124652544, 125045824, 125176897, 125439393, 125701696, 126094976, 126226049, 126488545, 126750848,
  127144128, 127275201, 127537697, 128848576, 128193280, 128324353]],
  [[128977792, 124521441, 124783680, 124914753, 125308352, 125570593, 125832832, 125963905, 126357504, 126619745,
  126881984, 127013057, 127406656, 128717473, 127931136, 128062209],
 [129108865, 124652512, 125045824, 125176897, 125439425, 125701664, 126094976, 126226049, 126488577, 126750816,
  127144128, 127275201, 127537729, 128848544, 128193280, 128324353]],
  [[129239968, 124521409, 124783680, 124914753, 125308384, 125570561, 125832832, 125963905, 126357536, 126619713,
  126881984, 127013057, 127406688, 128717441, 127931136, 128062209],
 [129371041, 124652480, 125045824, 125176897, 125439457, 125701632, 126094976, 126226049, 126488609, 126750784,
  127144128, 127275201, 127537761, 128848512, 128193280, 128324353]],
  [[129502144, 124783680, 124914753, 125570529, 125308416, 125832832, 125963905, 126619681, 126357568, 126881984,
  127013057, 128717409, 127406720, 127931136, 128062209],
 [129633217, 125045824, 125176897, 125701600, 125439489, 126094976, 126226049, 126750752, 126488641, 127144128,
  127275201, 128848480, 127537793, 128193280, 128324353]],
  [[129764320, 124783680, 124914753, 125570497, 125308448, 125832832, 125963905, 126619649, 126357600, 126881984,
  127013057, 128717377, 127406752, 127931136, 128062209],
 [129895393, 125045824, 125176897, 125701568, 125439521, 126094976, 126226049, 126750720, 126488673, 127144128,
  127275201, 128848448, 127537825, 128193280, 128324353]],
  [[130026496, 124783680, 124914753, 125570465, 125308480, 125832832, 125963905, 126619617, 126357632, 126881984,
  127013057, 128717345, 127406784, 127931136, 128062209],
 [130157569, 125045824, 125176897, 125701536, 125439553, 126094976, 126226049, 126750688, 126488705, 127144128,
  127275201, 128848416, 127537857, 128193280, 128324353]],
  [[130288672, 124783680, 124914753, 125570433, 125308512, 125832832, 125963905, 126619585, 126357664, 126881984,
  127013057, 128717313, 130552544, 127931136, 128062209],
 [130419745, 125045824, 125176897, 125701504, 125439585, 126094976, 126226049, 126750656, 126488737, 127144128,
  127275201, 128848384, 130683617, 128193280, 128324353]],
  [[130813312, 130944385, 130813344, 130944417, 130813376, 130944449, 130813408, 130944481, 130813440, 130944513,
  130813472, 130944545, 130813504, 130944577, 130813536, 130944609, 131338176, 131469249, 131338208, 131469281,
  131338240, 131469313, 131338272, 131469345, 131338304, 131469377, 131338336, 131469409, 131338368, 131469441,
  131338400, 131469473, 131863040, 131994113, 131863072, 131994145, 131863104, 131994177, 131863136, 131994209,
  131863168, 131994241, 131863200, 131994273, 131863232, 131994305, 132387552, 132518625, 132912192, 133043265,
  132912224, 133043297, 132912256, 133043329, 132912288, 133043361, 132912320, 133043393, 132912352, 133043425,
  132912384, 133043457, 132912416, 133043489, 133436992, 133568065, 133437024, 133568097, 133437056, 133568129,
  133437088, 133568161, 133437120, 133568193, 133437152, 133568225, 133437184, 133568257, 133437216, 133568289,
  133961792, 134092865, 133961824, 134092897, 133961856, 134092929, 133961888, 134092961, 133961920, 134092993,
  133961952, 134093025, 133961984, 134093057, 133962016, 134093089, 134486592, 134617665, 134486624, 134617697,
  134486656, 134617729, 134486688, 134617761, 134486720, 134617793, 134486752, 134617825, 134486784, 134617857,
  135011104, 135142177],
 [131075456, 131206529, 131075488, 131206561, 131075520, 131206593, 131075552, 131206625, 131075584, 131206657,
  131075616, 131206689, 131075648, 131206721, 131075680, 131206753, 131600320, 131731393, 131600352, 131731425,
  131600384, 131731457, 131600416, 131731489, 131600448, 131731521, 131600480, 131731553, 131600512, 131731585,
  131600544, 131731617, 132125184, 132256257, 132125216, 132256289, 132125248, 132256321, 132125280, 132256353,
  132125312, 132256385, 132125344, 132256417, 132125376, 132256449, 132649696, 132780769, 133174336, 133305409,
  133174368, 133305441, 133174400, 133305473, 133174432, 133305505, 133174464, 133305537, 133174496, 133305569,
  133174528, 133305601, 133174560, 133305633, 133699136, 133830209, 133699168, 133830241, 133699200, 133830273,
  133699232, 133830305, 133699264, 133830337, 133699296, 133830369, 133699328, 133830401, 133699360, 133830433,
  134223936, 134355009, 134223968, 134355041, 134224000, 134355073, 134224032, 134355105, 134224064, 134355137,
  134224096, 134355169, 134224128, 134355201, 134224160, 134355233, 134748736, 134879809, 134748768, 134879841,
  134748800, 134879873, 134748832, 134879905, 134748864, 134879937, 134748896, 134879969, 134748928, 134880001,
  135273248, 135404321]],
  [[135531616, 135793985, 136056160, 136187233, 136580768, 136843137, 137105312, 137236385, 137629920, 137892289,
  138154464, 138285537],
 [135662689, 135925056, 136318304, 136449377, 136711841, 136974208, 137367456, 137498529, 137760993, 138023360,
  138416608, 138547681]],
  [[138677376, 135793953, 136056160, 136187233, 136580800, 136843105, 137105312, 137236385, 137629952, 137892257,
  138154464, 138285537],
 [138808449, 135925024, 136318304, 136449377, 136711873, 136974176, 137367456, 137498529, 137761025, 138023328,
  138416608, 138547681]],
  [[138939552, 135793921, 136056160, 136187233, 136580832, 136843073, 137105312, 137236385, 137629984, 137892225,
  138154464, 138285537],
 [139070625, 135924992, 136318304, 136449377, 136711905, 136974144, 137367456, 137498529, 137761057, 138023296,
  138416608, 138547681]],
  [[139201728, 135793889, 136056160, 136187233, 136580864, 136843041, 137105312, 137236385, 137630016, 137892193,
  138154464, 138285537],
 [139332801, 135924960, 136318304, 136449377, 136711937, 136974112, 137367456, 137498529, 137761089, 138023264,
  138416608, 138547681]],
  [[139463904, 136056160, 136187233, 136843009, 136580896, 137105312, 137236385, 137892161, 137630048, 138154464,
  138285537],
 [139594977, 136318304, 136449377, 136974080, 136711969, 137367456, 137498529, 138023232, 137761121, 138416608,
  138547681]],
  [[139726080, 136056160, 136187233, 136842977, 136580928, 137105312, 137236385, 137892129, 137630080, 138154464,
  138285537],
 [139857153, 136318304, 136449377, 136974048, 136712001, 137367456, 137498529, 138023200, 137761153, 138416608,
  138547681]],
  [[139988256, 136056160, 136187233, 136842945, 136580960, 137105312, 137236385, 137892097, 137630112, 138154464,
  138285537],
 [140119329, 136318304, 136449377, 136974016, 136712033, 137367456, 137498529, 138023168, 137761185, 138416608,
  138547681]],
  [[140250432, 136056160, 136187233, 136842913, 136580992, 137105312, 137236385, 137892065, 137630144, 138154464,
  138285537],
 [140381505, 136318304, 136449377, 136973984, 136712065, 137367456, 137498529, 138023136, 137761217, 138416608,
  138547681]],
  [[140512928, 140644001, 140512960, 140644033, 140512992, 140644065, 140513024, 140644097, 140513056, 140644129,
  140513088, 140644161, 140513120, 140644193, 140513152, 140644225, 141037792, 141168865, 141037824, 141168897,
  141037856, 141168929, 141037888, 141168961, 141037920, 141168993, 141037952, 141169025, 141037984, 141169057,
  141038016, 141169089, 141562688, 141693761, 141562720, 141693793, 142087040, 142218113, 142087072, 142218145,
  142087104, 142218177, 142087136, 142218209, 142087168, 142218241, 142087200, 142218273, 142611776, 142742849,
  142611808, 142742881, 142611840, 142742913, 142611872, 142742945, 142611904, 142742977, 142611936, 142743009,
  142611968, 142743041, 142612000, 142743073, 143136576, 143267649, 143136608, 143267681, 143136640, 143267713,
  143136672, 143267745, 143136704, 143267777, 143136736, 143267809, 143136768, 143267841, 143136800, 143267873,
  143661376, 143792449, 143661408, 143792481, 143661440, 143792513, 143661472, 143792545, 143661504, 143792577,
  143661536, 143792609, 143661568, 143792641, 143661600, 143792673],
 [140775072, 140906145, 140775104, 140906177, 140775136, 140906209, 140775168, 140906241, 140775200, 140906273,
  140775232, 140906305, 140775264, 140906337, 140775296, 140906369, 141299936, 141431009, 141299968, 141431041,
  141300000, 141431073, 141300032, 141431105, 141300064, 141431137, 141300096, 141431169, 141300128, 141431201,
  141300160, 141431233, 141824832, 141955905, 141824864, 141955937, 142349184, 142480257, 142349216, 142480289,
  142349248, 142480321, 142349280, 142480353, 142349312, 142480385, 142349344, 142480417, 142873920, 143004993,
  142873952, 143005025, 142873984, 143005057, 142874016, 143005089, 142874048, 143005121, 142874080, 143005153,
  142874112, 143005185, 142874144, 143005217, 143398720, 143529793, 143398752, 143529825, 143398784, 143529857,
  143398816, 143529889, 143398848, 143529921, 143398880, 143529953, 143398912, 143529985, 143398944, 143530017,
  143923520, 144054593, 143923552, 144054625, 143923584, 144054657, 143923616, 144054689, 143923648, 144054721,
  143923680, 144054753, 143923712, 144054785, 143923744, 144054817]],
  [[144182656, 144445025, 144707200, 144838273, 145231808, 145494177, 145756352, 145887425, 146280960, 146543329,
  146805504, 146936577],
 [144313729, 144576096, 144969344, 145100417, 145362881, 145625248, 146018496, 146149569, 146412033, 146674400,
  147067648, 147198721]],
  [[147328416, 144444993, 144707200, 144838273, 145231840, 145494145, 145756352, 145887425, 146280992, 147591873,
  146805504, 146936577],
 [147459489, 144576064, 144969344, 145100417, 145362913, 145625216, 146018496, 146149569, 146412065, 147722944,
  147067648, 147198721]],
  [[147852736, 144444961, 144707200, 144838273, 145231872, 145494113, 145756352, 145887425, 146281024, 147591841,
  146805504, 146936577],
 [147983809, 144576032, 144969344, 145100417, 145362945, 145625184, 146018496, 146149569, 146412097, 147722912,
  147067648, 147198721]],
  [[148114912, 144444929, 144707200, 144838273, 145231904, 145494081, 145756352, 145887425, 146281056, 147591809,
  146805504, 146936577],
 [148245985, 144576000, 144969344, 145100417, 145362977, 145625152, 146018496, 146149569, 146412129, 147722880,
  147067648, 147198721]],
  [[148377088, 144707200, 144838273, 145494049, 145231936, 145756352, 145887425, 147591777, 146281088, 146805504,
  146936577],
 [148508161, 144969344, 145100417, 145625120, 145363009, 146018496, 146149569, 147722848, 146412161, 147067648,
  147198721]],
  [[148639264, 144707200, 144838273, 145494017, 145231968, 145756352, 145887425, 147591745, 146281120, 146805504,
  146936577],
 [148770337, 144969344, 145100417, 145625088, 145363041, 146018496, 146149569, 147722816, 146412193, 147067648,
  147198721]],
  [[148901440, 144707200, 144838273, 145493985, 145232000, 145756352, 145887425, 147591713, 146281152, 146805504,
  146936577],
 [149032513, 144969344, 145100417, 145625056, 145363073, 146018496, 146149569, 147722784, 146412225, 147067648,
  147198721]],
  [[149163616, 144707200, 144838273, 145493953, 145232032, 145756352, 145887425, 147591681, 149426912, 146805504,
  146936577],
 [149294689, 144969344, 145100417, 145625024, 145363105, 146018496, 146149569, 147722752, 149557985, 147067648,
  147198721]],
  [[149688256, 149819329, 149688288, 149819361, 149688320, 149819393, 149688352, 149819425, 149688384, 149819457,
  149688416, 149819489, 149688448, 149819521, 149688480, 149819553, 150213120, 150344193, 150213152, 150344225,
  150213184, 150344257, 150213216, 150344289, 150213248, 150344321, 150213280, 150344353, 150213312, 150344385,
  150737632, 150868705, 151262272, 151393345, 151262304, 151393377, 151262336, 151393409, 151262368, 151393441,
  151262400, 151393473, 151262432, 151393505, 151262464, 151393537, 151262496, 151393569, 151787072, 151918145,
  151787104, 151918177, 151787136, 151918209, 151787168, 151918241, 151787200, 151918273, 151787232, 151918305,
  151787264, 151918337, 151787296, 151918369, 152311872, 152442945, 152311904, 152442977, 152311936, 152443009,
  152311968, 152443041, 152312000, 152443073, 152312032, 152443105, 152312064, 152443137, 152312096, 152443169,
  152836672, 152967745, 152836704, 152967777, 152836736, 152967809, 152836768, 152967841, 152836800, 152967873,
  152836832, 152967905, 152836864, 152967937, 153361184, 153492257],
 [149950400, 150081473, 149950432, 150081505, 149950464, 150081537, 149950496, 150081569, 149950528, 150081601,
  149950560, 150081633, 149950592, 150081665, 149950624, 150081697, 150475264, 150606337, 150475296, 150606369,
  150475328, 150606401, 150475360, 150606433, 150475392, 150606465, 150475424, 150606497, 150475456, 150606529,
  150999776, 151130849, 151524416, 151655489, 151524448, 151655521, 151524480, 151655553, 151524512, 151655585,
  151524544, 151655617, 151524576, 151655649, 151524608, 151655681, 151524640, 151655713, 152049216, 152180289,
  152049248, 152180321, 152049280, 152180353, 152049312, 152180385, 152049344, 152180417, 152049376, 152180449,
  152049408, 152180481, 152049440, 152180513, 152574016, 152705089, 152574048, 152705121, 152574080, 152705153,
  152574112, 152705185, 152574144, 152705217, 152574176, 152705249, 152574208, 152705281, 152574240, 152705313,
  153098816, 153229889, 153098848, 153229921, 153098880, 153229953, 153098912, 153229985, 153098944, 153230017,
  153098976, 153230049, 153099008, 153230081, 153623328, 153754401]],
  [[153882272, 154144641, 154406816, 154537889, 154931424, 155193793, 155455968, 155587041],
 [154013345, 154275712, 154668960, 154800033, 155062497, 155324864, 155718112, 155849185]],
  [[155979456, 154144609, 154406816, 154537889, 154931456, 155193761, 155455968, 155587041],
 [156110529, 154275680, 154668960, 154800033, 155062529, 155324832, 155718112, 155849185]],
  [[156241632, 154144577, 154406816, 154537889, 154931488, 155193729, 155455968, 155587041],
 [156372705, 154275648, 154668960, 154800033, 155062561, 155324800, 155718112, 155849185]],
  [[156503808, 154144545, 154406816, 154537889, 154931520, 155193697, 155455968, 155587041],
 [156634881, 154275616, 154668960, 154800033, 155062593, 155324768, 155718112, 155849185]],
  [[156765984, 154406816, 154537889, 155193665, 154931552, 155455968, 155587041],
 [156897057, 154668960, 154800033, 155324736, 155062625, 155718112, 155849185]],
  [[157028160, 154406816, 154537889, 155193633, 154931584, 155455968, 155587041],
 [157159233, 154668960, 154800033, 155324704, 155062657, 155718112, 155849185]],
  [[157290336, 154406816, 154537889, 155193601, 154931616, 155455968, 155587041],
 [157421409, 154668960, 154800033, 155324672, 155062689, 155718112, 155849185]],
  [[157552512, 154406816, 154537889, 155193569, 154931648, 155455968, 155587041],
 [157683585, 154668960, 154800033, 155324640, 155062721, 155718112, 155849185]],
  [[157815008, 157946081, 157815040, 157946113, 157815072, 157946145, 157815104, 157946177, 157815136, 157946209,
  157815168, 157946241, 157815200, 157946273, 157815232, 157946305, 158339904, 158470977, 158339936, 158471009,
  158864256, 158995329, 158864288, 158995361, 158864320, 158995393, 158864352, 158995425, 158864384, 158995457,
  158864416, 158995489, 159388992, 159520065, 159389024, 159520097, 159389056, 159520129, 159389088, 159520161,
  159389120, 159520193, 159389152, 159520225, 159389184, 159520257, 159389216, 159520289, 159913792, 160044865,
  159913824, 160044897, 159913856, 160044929, 159913888, 160044961, 159913920, 160044993, 159913952, 160045025,
  159913984, 160045057, 159914016, 160045089, 160438592, 160569665, 160438624, 160569697, 160438656, 160569729,
  160438688, 160569761, 160438720, 160569793, 160438752, 160569825, 160438784, 160569857, 160438816, 160569889],
 [158077152, 158208225, 158077184, 158208257, 158077216, 158208289, 158077248, 158208321, 158077280, 158208353,
  158077312, 158208385, 158077344, 158208417, 158077376, 158208449, 158602048, 158733121, 158602080, 158733153,
  159126400, 159257473, 159126432, 159257505, 159126464, 159257537, 159126496, 159257569, 159126528, 159257601,
  159126560, 159257633, 159651136, 159782209, 159651168, 159782241, 159651200, 159782273, 159651232, 159782305,
  159651264, 159782337, 159651296, 159782369, 159651328, 159782401, 159651360, 159782433, 160175936, 160307009,
  160175968, 160307041, 160176000, 160307073, 160176032, 160307105, 160176064, 160307137, 160176096, 160307169,
  160176128, 160307201, 160176160, 160307233, 160700736, 160831809, 160700768, 160831841, 160700800, 160831873,
  160700832, 160831905, 160700864, 160831937, 160700896, 160831969, 160700928, 160832001, 160700960, 160832033]],
  [[160960448, 161222817, 161484992, 161616065, 162009600, 162271969, 162534144, 162665217],
 [161091521, 161353888, 161747136, 161878209, 162140673, 162403040, 162796288, 162927361]],
  [[163057632, 161222785, 161484992, 161616065, 162009632, 163320513, 162534144, 162665217],
 [163188705, 161353856, 161747136, 161878209, 162140705, 163451584, 162796288, 162927361]]
]
private def rb_n2_2 : List (List (List Nat)) := [
  [[163581952, 161222753, 161484992, 161616065, 162009664, 163320481, 162534144, 162665217],
 [163713025, 161353824, 161747136, 161878209, 162140737, 163451552, 162796288, 162927361]],
  [[163844128, 161222721, 161484992, 161616065, 162009696, 163320449, 162534144, 162665217],
 [163975201, 161353792, 161747136, 161878209, 162140769, 163451520, 162796288, 162927361]],
  [[164106304, 161484992, 161616065, 163320417, 162009728, 162534144, 162665217],
 [164237377, 161747136, 161878209, 163451488, 162140801, 162796288, 162927361]],
  [[164368480, 161484992, 161616065, 163320385, 162009760, 162534144, 162665217],
 [164499553, 161747136, 161878209, 163451456, 162140833, 162796288, 162927361]],
  [[164630656, 161484992, 161616065, 163320353, 162009792, 162534144, 162665217],
 [164761729, 161747136, 161878209, 163451424, 162140865, 162796288, 162927361]],
  [[164892832, 161484992, 161616065, 163320321, 165155552, 162534144, 162665217],
 [165023905, 161747136, 161878209, 163451392, 165286625, 162796288, 162927361]],
  [[165417472, 165548545, 165417504, 165548577, 165417536, 165548609, 165417568, 165548641, 165417600, 165548673,
  165417632, 165548705, 165417664, 165548737, 165941984, 166073057, 166466624, 166597697, 166466656, 166597729,
  166466688, 166597761, 166466720, 166597793, 166466752, 166597825, 166466784, 166597857, 166466816, 166597889,
  166466848, 166597921, 166991424, 167122497, 166991456, 167122529, 166991488, 167122561, 166991520, 167122593,
  166991552, 167122625, 166991584, 167122657, 166991616, 167122689, 166991648, 167122721, 167516224, 167647297,
  167516256, 167647329, 167516288, 167647361, 167516320, 167647393, 167516352, 167647425, 167516384, 167647457,
  167516416, 167647489, 167516448, 167647521, 168041024, 168172097, 168041056, 168172129, 168041088, 168172161,
  168041120, 168172193, 168041152, 168172225, 168041184, 168172257, 168041216, 168172289, 168565536, 168696609],
 [165679616, 165810689, 165679648, 165810721, 165679680, 165810753, 165679712, 165810785, 165679744, 165810817,
  165679776, 165810849, 165679808, 165810881, 166204128, 166335201, 166728768, 166859841, 166728800, 166859873,
  166728832, 166859905, 166728864, 166859937, 166728896, 166859969, 166728928, 166860001, 166728960, 166860033,
  166728992, 166860065, 167253568, 167384641, 167253600, 167384673, 167253632, 167384705, 167253664, 167384737,
  167253696, 167384769, 167253728, 167384801, 167253760, 167384833, 167253792, 167384865, 167778368, 167909441,
  167778400, 167909473, 167778432, 167909505, 167778464, 167909537, 167778496, 167909569, 167778528, 167909601,
  167778560, 167909633, 167778592, 167909665, 168303168, 168434241, 168303200, 168434273, 168303232, 168434305,
  168303264, 168434337, 168303296, 168434369, 168303328, 168434401, 168303360, 168434433, 168827680, 168958753]],
  [[169087200, 169349569, 169611744, 169742817], [169218273, 169480640, 169873888, 170004961]],
  [[170135808, 169349537, 169611744, 169742817], [170266881, 169480608, 169873888, 170004961]],
  [[170397984, 169349505, 169611744, 169742817], [170529057, 169480576, 169873888, 170004961]],
  [[170660160, 169349473, 169611744, 169742817], [170791233, 169480544, 169873888, 170004961]],
  [[170922336, 169611744, 169742817], [171053409, 169873888, 170004961]],
  [[171184512, 169611744, 169742817], [171315585, 169873888, 170004961]],
  [[171446688, 169611744, 169742817], [171577761, 169873888, 170004961]],
  [[171708864, 169611744, 169742817], [171839937, 169873888, 170004961]],
  [[171971392, 172102465, 171971424, 172102497, 172495744, 172626817, 172495776, 172626849, 172495808, 172626881,
  172495840, 172626913, 172495872, 172626945, 172495904, 172626977, 173020480, 173151553, 173020512, 173151585,
  173020544, 173151617, 173020576, 173151649, 173020608, 173151681, 173020640, 173151713, 173020672, 173151745,
  173020704, 173151777, 173545280, 173676353, 173545312, 173676385, 173545344, 173676417, 173545376, 173676449,
  173545408, 173676481, 173545440, 173676513, 173545472, 173676545, 173545504, 173676577, 174070080, 174201153,
  174070112, 174201185, 174070144, 174201217, 174070176, 174201249, 174070208, 174201281, 174070240, 174201313,
  174070272, 174201345, 174070304, 174201377],
 [172233536, 172364609, 172233568, 172364641, 172757888, 172888961, 172757920, 172888993, 172757952, 172889025,
  172757984, 172889057, 172758016, 172889089, 172758048, 172889121, 173282624, 173413697, 173282656, 173413729,
  173282688, 173413761, 173282720, 173413793, 173282752, 173413825, 173282784, 173413857, 173282816, 173413889,
  173282848, 173413921, 173807424, 173938497, 173807456, 173938529, 173807488, 173938561, 173807520, 173938593,
  173807552, 173938625, 173807584, 173938657, 173807616, 173938689, 173807648, 173938721, 174332224, 174463297,
  174332256, 174463329, 174332288, 174463361, 174332320, 174463393, 174332352, 174463425, 174332384, 174463457,
  174332416, 174463489, 174332448, 174463521]],
  [[174592512, 174854881, 175117056, 175248129], [174723585, 174985952, 175379200, 175510273]],
  [[175641120, 175903425, 175117056, 175248129], [175772193, 176034496, 175379200, 175510273]],
  [[176165440, 175903393, 175117056, 175248129], [176296513, 176034464, 175379200, 175510273]],
  [[176427616, 175903361, 175117056, 175248129], [176558689, 176034432, 175379200, 175510273]],
  [[176689792, 175117056, 175248129], [176820865, 175379200, 175510273]],
  [[176951968, 175117056, 175248129], [177083041, 175379200, 175510273]],
  [[177214144, 175117056, 175248129], [177345217, 175379200, 175510273]],
  [[177476320, 177738496, 177869569], [177607393, 178000640, 178131713]],
  [[178263104, 178394177, 178263136, 178394209, 178263168, 178394241, 178263200, 178394273, 178263232, 178394305,
  178263264, 178394337, 178263296, 178394369, 178263328, 178394401, 178787904, 178918977, 178787936, 178919009,
  178787968, 178919041, 178788000, 178919073, 178788032, 178919105, 178788064, 178919137, 178788096, 178919169,
  178788128, 178919201, 179312704, 179443777, 179312736, 179443809, 179312768, 179443841, 179312800, 179443873,
  179312832, 179443905, 179312864, 179443937, 179312896, 179443969, 179312928, 179444001, 179837504, 179968577,
  179837536, 179968609, 179837568, 179968641, 179837600, 179968673, 179837632, 179968705, 179837664, 179968737,
  179837696, 179968769, 180362016, 180493089],
 [178525248, 178656321, 178525280, 178656353, 178525312, 178656385, 178525344, 178656417, 178525376, 178656449,
  178525408, 178656481, 178525440, 178656513, 178525472, 178656545, 179050048, 179181121, 179050080, 179181153,
  179050112, 179181185, 179050144, 179181217, 179050176, 179181249, 179050208, 179181281, 179050240, 179181313,
  179050272, 179181345, 179574848, 179705921, 179574880, 179705953, 179574912, 179705985, 179574944, 179706017,
  179574976, 179706049, 179575008, 179706081, 179575040, 179706113, 179575072, 179706145, 180099648, 180230721,
  180099680, 180230753, 180099712, 180230785, 180099744, 180230817, 180099776, 180230849, 180099808, 180230881,
  180099840, 180230913, 180624160, 180755233]],
  [[]],
  [[180884288, 181146657, 181409088, 181671457, 181933888, 182196257, 182458688, 182721057],
 [181015361, 181277728, 181540161, 181802528, 182064961, 182327328, 182589761, 182852128]],
  [[182981472, 181146625, 181409120, 181671425, 181933920, 182196225, 182458720, 182721025],
 [183112545, 181277696, 181540193, 181802496, 182064993, 182327296, 182589793, 182852096]],
  [[183243648, 183505889, 183768448, 184030689, 184293248, 184555489, 184818048, 185080289],
 [183374721, 183636960, 183899521, 184161760, 184424321, 184686560, 184949121, 185211360]],
  [[185340832, 183505857, 183768480, 184030657, 184293280, 184555457, 184818080, 185080257],
 [185471905, 183636928, 183899553, 184161728, 184424353, 184686528, 184949153, 185211328]],
  [[185603008, 184030625, 183768512, 184555425, 184293312, 185080225, 184818112],
 [185734081, 184161696, 183899585, 184686496, 184424385, 185211296, 184949185]],
  [[185865184, 184030593, 183768544, 184555393, 184293344, 185080193, 184818144],
 [185996257, 184161664, 183899617, 184686464, 184424417, 185211264, 184949217]],
  [[186127360, 184030561, 183768576, 184555361, 184293376, 185080161, 184818176],
 [186258433, 184161632, 183899649, 184686432, 184424449, 185211232, 184949249]],
  [[186389536, 184030529, 183768608, 184555329, 184293408, 185080129, 184818208],
 [186520609, 184161600, 183899681, 184686400, 184424481, 185211200, 184949281]],
  [[186651712, 186914081, 187176512, 187438881, 187701312, 187963681, 188226112, 188488481],
 [186782785, 187045152, 187307585, 187569952, 187832385, 188094752, 188357185, 188619552]],
  [[188748896, 186914049, 187176544, 187438849, 187701344, 187963649, 188226144, 189012737],
 [188879969, 187045120, 187307617, 187569920, 187832417, 188094720, 188357217, 189143808]],
  [[189273216, 186914017, 187176576, 187438817, 187701376, 187963617, 188226176, 189012705],
 [189404289, 187045088, 187307649, 187569888, 187832449, 188094688, 188357249, 189143776]],
  [[189535392, 186913985, 187176608, 187438785, 187701408, 187963585, 188226208, 189012673],
 [189666465, 187045056, 187307681, 187569856, 187832481, 188094656, 188357281, 189143744]],
  [[189797568, 187438753, 187176640, 187963553, 187701440, 189012641, 188226240],
 [189928641, 187569824, 187307713, 188094624, 187832513, 189143712, 188357313]],
  [[190059744, 187438721, 187176672, 187963521, 187701472, 189012609, 188226272],
 [190190817, 187569792, 187307745, 188094592, 187832545, 189143680, 188357345]],
  [[190321920, 187438689, 187176704, 187963489, 187701504, 189012577, 188226304],
 [190452993, 187569760, 187307777, 188094560, 187832577, 189143648, 188357377]],
  [[190584096, 187438657, 187176736, 187963457, 187701536, 189012545, 190847776],
 [190715169, 187569728, 187307809, 188094528, 187832609, 189143616, 190978849]],
  [[191108416, 191370785, 191633216, 191895585, 192158016, 192420385],
 [191239489, 191501856, 191764289, 192026656, 192289089, 192551456]],
  [[192681312, 191370753, 191633248, 191895553, 192158048, 192420353],
 [192812385, 191501824, 191764321, 192026624, 192289121, 192551424]],
  [[192943488, 191370721, 191633280, 191895521, 192158080, 192420321],
 [193074561, 191501792, 191764353, 192026592, 192289153, 192551392]],
  [[193205664, 191370689, 191633312, 191895489, 192158112, 192420289],
 [193336737, 191501760, 191764385, 192026560, 192289185, 192551360]],
  [[193467840, 191895457, 191633344, 192420257, 192158144], [193598913, 192026528, 191764417, 192551328, 192289217]],
  [[193730016, 191895425, 191633376, 192420225, 192158176], [193861089, 192026496, 191764449, 192551296, 192289249]],
  [[193992192, 191895393, 191633408, 192420193, 192158208], [194123265, 192026464, 191764481, 192551264, 192289281]],
  [[194254368, 191895361, 191633440, 192420161, 192158240], [194385441, 192026432, 191764513, 192551232, 192289313]],
  [[194516544, 194778913, 195041344, 195303713, 195566144, 195828513],
 [194647617, 194909984, 195172417, 195434784, 195697217, 195959584]],
  [[196089440, 194778881, 195041376, 195303681, 195566176, 196352769],
 [196220513, 194909952, 195172449, 195434752, 195697249, 196483840]],
  [[196613760, 194778849, 195041408, 195303649, 195566208, 196352737],
 [196744833, 194909920, 195172481, 195434720, 195697281, 196483808]],
  [[196875936, 194778817, 195041440, 195303617, 195566240, 196352705],
 [197007009, 194909888, 195172513, 195434688, 195697313, 196483776]],
  [[197138112, 195303585, 195041472, 196352673, 195566272], [197269185, 195434656, 195172545, 196483744, 195697345]],
  [[197400288, 195303553, 195041504, 196352641, 195566304], [197531361, 195434624, 195172577, 196483712, 195697377]],
  [[197662464, 195303521, 195041536, 196352609, 195566336], [197793537, 195434592, 195172609, 196483680, 195697409]],
  [[197924640, 195303489, 195041568, 196352577, 198187808], [198055713, 195434560, 195172641, 196483648, 198318881]],
  [[198448960, 198711329, 198973760, 199236129], [198580033, 198842400, 199104833, 199367200]],
  [[199497568, 198711297, 198973792, 199236097], [199628641, 198842368, 199104865, 199367168]],
  [[199759744, 198711265, 198973824, 199236065], [199890817, 198842336, 199104897, 199367136]],
  [[200021920, 198711233, 198973856, 199236033], [200152993, 198842304, 199104929, 199367104]],
  [[200284096, 199236001, 198973888], [200415169, 199367072, 199104961]],
  [[200546272, 199235969, 198973920], [200677345, 199367040, 199104993]]
]
private def rb_n2_3 : List (List (List Nat)) := [
  [[200808448, 199235937, 198973952], [200939521, 199367008, 199105025]],
  [[201070624, 199235905, 198973984], [201201697, 199366976, 199105057]],
  [[201332800, 201595169, 201857600, 202119969], [201463873, 201726240, 201988673, 202251040]],
  [[202381408, 201595137, 201857632, 202644225], [202512481, 201726208, 201988705, 202775296]],
  [[202905728, 201595105, 201857664, 202644193], [203036801, 201726176, 201988737, 202775264]],
  [[203167904, 201595073, 201857696, 202644161], [203298977, 201726144, 201988769, 202775232]],
  [[203430080, 202644129, 201857728], [203561153, 202775200, 201988801]],
  [[203692256, 202644097, 201857760], [203823329, 202775168, 201988833]],
  [[203954432, 202644065, 201857792], [204085505, 202775136, 201988865]],
  [[204216608, 202644033, 204479264], [204347681, 202775104, 204610337]],
  [[204740928, 205003297], [204872001, 205134368]],
  [[205265248, 205003265], [205396321, 205134336]],
  [[205527424, 205003233], [205658497, 205134304]],
  [[205789600, 205003201], [205920673, 205134272]],
  [[206051776], [206182849]],
  [[206313952], [206445025]],
  [[206576128], [206707201]],
  [[206838304], [206969377]],
  [[207100480, 207362849], [207231553, 207493920]],
  [[207624800, 207887105], [207755873, 208018176]],
  [[208149120, 207887073], [208280193, 208018144]],
  [[208411296, 207887041], [208542369, 208018112]],
  [[208673472], [208804545]],
  [[208935648], [209066721]],
  [[209197824], [209328897]],
  [[209460000], [209591073]]
]
private def ds_n2_0 : List (Array (Option Nat)) := [
  #[none, some 1, some 2, some 3, none, some 5],
  #[some 6, none, some 8, some 9, some 10, none],
  #[some 12, some 13, none, none, some 16, some 17],
  #[none, some 1, some 2, some 3, none, some 5],
  #[some 6, none, some 8, some 9, some 10, none],
  #[some 12, some 13, none, none, some 16, some 17],
  #[none, some 25, some 26, some 27, none, some 29],
  #[some 30, none, some 32, some 33, some 34, none],
  #[some 36, some 37, none, none, some 40, some 41],
  #[none, some 25, some 26, some 27, none, some 29],
  #[some 30, none, some 32, some 33, some 34, none],
  #[some 36, some 37, none, none, some 40, some 41],
  #[some 48, some 49, none, none, some 52, some 53],
  #[none, some 55, some 56, some 57, none, some 59],
  #[some 60, none, some 62, some 63, some 64, none],
  #[some 48, some 49, none, none, some 52, some 53],
  #[none, some 55, some 56, some 57, none, some 59],
  #[some 60, none, some 62, some 63, some 64, none],
  #[some 72, none, some 74, some 75, some 76, none],
  #[some 78, some 79, none, none, some 82, some 83],
  #[none, some 85, some 86, some 87, none, some 89],
  #[some 72, none, some 74, some 75, some 76, none],
  #[some 78, some 79, none, none, some 82, some 83],
  #[none, some 85, some 86, some 87, none, some 89],
  #[none, some 97, some 98, some 99, none, some 101],
  #[some 102, none, some 104, some 105, some 106, none],
  #[some 108, some 109, none, none, some 112, some 113],
  #[none, some 97, some 98, some 99, none, some 101],
  #[some 102, none, some 104, some 105, some 106, none],
  #[some 108, some 109, none, none, some 112, some 113],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def ds_n2_1 : List (Array (Option Nat)) := [
  #[],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[none, some 331, none, some 333, none, some 335, none, some 337, none, some 339, none, some 341],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def ds_n2_2 : List (Array (Option Nat)) := [
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
private def ds_n2_3 : List (Array (Option Nat)) := [
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[],
  #[]
]
def shTopDrf_n2 : List SymTerm := []
def shLoopDrf_n2 : List SymTerm := [pt0, pt1, pt2, pt3, pt4, pt5, pt6, pt7, pt8, pt9, pt10, pt11, pt12, pt13, pt14, pt15, pt16, pt17, pt18, pt19, pt20, pt21, pt22, pt23, pt24, pt25, pt26, pt27, pt28, pt29, pt30, pt31, pt32, pt33, pt34, pt35, pt36, pt37, pt38, pt39, pt40, pt41, pt42, pt43, pt44, pt45, pt46, pt47, pt48, pt49, pt50, pt51, pt52, pt53, pt54, pt55, pt56, pt57, pt58, pt59, pt60, pt61, pt62, pt63, pt64, pt65, pt66, pt67, pt68, pt69, pt70, pt71, pt72, pt73, pt74, pt75, pt76, pt77, pt78, pt79, pt80, pt81, pt82, pt83, pt84, pt85, pt86, pt87, pt88, pt89, pt90, pt91, pt92, pt93, pt94, pt95, pt96, pt97, pt98, pt99, pt100, pt101, pt102, pt103, pt104, pt105, pt106, pt107, pt108, pt109, pt110, pt111, pt112, pt113, pt114]
def specDrf_n2 : CaseSpec2DFast := {
  gMetas := [⟨true, 3, 0, 2, 2, true, 0, 0, 8⟩, ⟨false, 0, 0, 0, 1, false, 0, 0, 0⟩, ⟨true, 18, 0, 2, 2, true, 2, 1, 8⟩, ⟨true, 3, 0, 2, 2, true, 2, 1, 8⟩, ⟨true, 3, 0, 2, 2, true, 0, 0, 16⟩, ⟨false, 0, 0, 0, 1, false, 0, 0, 0⟩, ⟨true, 2, 0, 2, 2, false, 0, 0, 0⟩, ⟨true, 2, 0, 2, 2, false, 0, 0, 0⟩],
  anchors := (List.flatten [anc_n2_0, anc_n2_1, anc_n2_2, anc_n2_3, anc_n2_4, anc_n2_5, anc_n2_6]).toArray,
  caseDag := (List.flatten [cd_n2_0, cd_n2_1]).toArray,
  caseOverrides := [(9, 1)],
  modKeys := #[
  (some (0, 0, 0), some (3, 0, 8)),
  (some (0, 0, 0), some (3, 1, 8)),
  (some (0, 0, 0), some (3, 2, 8)),
  (some (0, 1, 0), some (3, 0, 8)),
  (some (0, 1, 0), some (3, 1, 8)),
  (some (0, 1, 0), some (3, 2, 8)),
  (some (0, 0, 0), some (1, 0, 8)),
  (some (0, 0, 0), some (2, 0, 8)),
  (some (0, 0, 0), some (2, 0, 16)),
  (some (0, 0, 0), some (4, 0, 16)),
  (some (0, 0, 0), some (6, 0, 16)),
  (some (0, 0, 0), some (6, 1, 16)),
  (some (0, 0, 0), some (6, 2, 16)),
  (some (0, 0, 0), some (6, 3, 16)),
  (some (0, 0, 0), some (6, 4, 16)),
  (some (0, 0, 0), some (6, 5, 16)),
  (some (0, 1, 0), some (6, 0, 16)),
  (some (0, 1, 0), some (6, 1, 16)),
  (some (0, 1, 0), some (6, 2, 16)),
  (some (0, 1, 0), some (6, 3, 16)),
  (some (0, 1, 0), some (6, 4, 16)),
  (some (0, 1, 0), some (6, 5, 16)),
  (some (0, 0, 0), none),
  (some (0, 1, 0), none)
],
  guardSpecs := #[
  ⟨31, [0]⟩,
  ⟨110, [32]⟩,
  ⟨14, tids_0⟩,
  ⟨412, tids_1⟩,
  ⟨414, tids_1⟩,
  ⟨474, [128]⟩,
  ⟨500, tids_2⟩,
  ⟨501, tids_2⟩
],
  addrSpecs := (List.flatten [as_n2_0, as_n2_1, as_n2_2, as_n2_3]).toArray,
  accessInfos := (List.flatten [ai_n2_0, ai_n2_1, ai_n2_2, ai_n2_3]).toArray,
  syncKeys := (List.flatten [sk_n2_0, sk_n2_1, sk_n2_2]).toArray,
  syncSlotIds := (List.flatten [sid_n2_0, sid_n2_1, sid_n2_2, sid_n2_3]).toArray,
  ruleEntries := (List.flatten [re_n2_0, re_n2_1, re_n2_2, re_n2_3, re_n2_4, re_n2_5, re_n2_6, re_n2_7, re_n2_8, re_n2_9, re_n2_10, re_n2_11, re_n2_12, re_n2_13, re_n2_14, re_n2_15, re_n2_16, re_n2_17, re_n2_18, re_n2_19, re_n2_20, re_n2_21, re_n2_22, re_n2_23, re_n2_24, re_n2_25, re_n2_26, re_n2_27, re_n2_28, re_n2_29, re_n2_30, re_n2_31, re_n2_32, re_n2_33, re_n2_34, re_n2_35, re_n2_36, re_n2_37, re_n2_38, re_n2_39, re_n2_40, re_n2_41, re_n2_42, re_n2_43, re_n2_44, re_n2_45, re_n2_46, re_n2_47, re_n2_48, re_n2_49]).toArray,
  rulesBySlot := (List.flatten [rb_n2_0, rb_n2_1, rb_n2_2, rb_n2_3]).toArray,
  deadSlotGuardIdxs := (List.flatten [ds_n2_0, ds_n2_1, ds_n2_2, ds_n2_3]).toArray
}

theorem chkDrf_n2 :
    checkCase2DFastBase summary { xMax := 0, qMax := 1, nQ := 0, nC := 2, sumMax := 2, tQ := 0, tC := 1 } tmapValsDrf_n2 (dgSm100BaseAtoms 8 6 (.aff (Aff3.const 1)) (.aff (Aff3.const 2))) shTopDrf_n2 shLoopDrf_n2 64 specDrf_n2 = true := by native_decide

private theorem chkSyncSliceAll_n2 :
    checkSyncRulesSlice2D summary.sync 1 specDrf_n2.gMetas specDrf_n2.anchors specDrf_n2.syncKeys specDrf_n2.ruleEntries 0 specDrf_n2.ruleEntries.size = true := by native_decide

theorem chkSyncRules_n2 : SyncRulesValid2D summary.sync 1 specDrf_n2 :=
  syncRulesValid2D_of_slice chkSyncSliceAll_n2

end DeepGEMM.sm100_fp8_fp4_gemm_1d1d_impl.sm100_d72bd7383c.DRF
