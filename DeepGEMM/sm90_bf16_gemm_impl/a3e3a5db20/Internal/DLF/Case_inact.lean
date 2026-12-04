import DeepGEMM.sm90_bf16_gemm_impl.a3e3a5db20.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm19sm90_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj64ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0ELb0EN7cutlass10bfloat16_tEEEvPijjj14CUtensorMap_stS8_S8_

namespace DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DLF

def tmapVals_inact : List (Nat × ℤ) := ([(64, 16384), (192, 16384)] : List (Nat × Nat)).map (fun x => (x.1, Int.ofNat x.2))

private def pt0 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.param 8 (PtxSem.Semantics.Width.w32))) (SymTerm.const 127)) (SymTerm.const 7)) (SymTerm.const 5)
private def pt1 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.max)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.div)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt   false   (PtxSem.Semantics.Width.w32)   false   (PtxSem.Semantics.Width.w64)   (PtxSem.Semantics.Width.w64)) (pt0)) (SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt   false   (PtxSem.Semantics.Width.w32)   false   (PtxSem.Semantics.Width.w64)   (PtxSem.Semantics.Width.w64)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.const 132) (SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX)))))) (SymTerm.const 131)) (SymTerm.const 132))) (SymTerm.const 1)
private def pt2 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt1) (SymTerm.const 3))
private def pt3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt1) (SymTerm.const 3)
private def pt4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt3)
private def pt5 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt4) (SymTerm.const 11) (SymTerm.const 0)
private def pt6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt3)
private def pt7 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt6) (SymTerm.const 11) (SymTerm.const 0)
private def pt8 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.ge)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))) (pt0))
private def pt9 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt8) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt5) (pt7))) (SymTerm.const 0)
private def pt10 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt8) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt4) (SymTerm.const 10) (SymTerm.const 0)) (pt7))) (SymTerm.const 0)
private def pt11 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt8) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt2) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt5) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt6) (SymTerm.const 10) (SymTerm.const 0)))) (SymTerm.const 0)
private def pt12 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 4)
private def pt13 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.rem)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt12) (SymTerm.const 6)
private def pt14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3)
private def pt16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt14) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt15) (SymTerm.const 0))
private def pt17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3))
private def pt18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt15)
private def pt19 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt18) (SymTerm.const 11) (SymTerm.const 0)
private def pt20 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt15)
private def pt21 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt20) (SymTerm.const 11) (SymTerm.const 0)
private def pt22 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt17) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt19) (pt21))
private def pt23 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt14) (pt22) (SymTerm.const 0)) (SymTerm.const 1)
private def pt24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt23) (SymTerm.const 2)) (SymTerm.const 0)
private def pt25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt14) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt15) (SymTerm.const 1))
private def pt26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt14) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt15) (SymTerm.const 2))
private def pt27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.div)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.rem)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt12) (SymTerm.const 12)) (SymTerm.const 6)) (SymTerm.const 1)
private def pt28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt17) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt18) (SymTerm.const 10) (SymTerm.const 0)) (pt21))
private def pt29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt14) (pt28) (SymTerm.const 0)) (SymTerm.const 1)
private def pt30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt29) (SymTerm.const 2)) (SymTerm.const 0)
private def pt31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt17) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt19) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt20) (SymTerm.const 10) (SymTerm.const 0)))
private def pt32 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt14) (pt31) (SymTerm.const 0)) (SymTerm.const 1)
private def pt33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt32) (SymTerm.const 2)) (SymTerm.const 0)
private def pt34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 64) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 2) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt35) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt14) (SymTerm.const 1) (SymTerm.const 0))
private def pt37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt38 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt37) (SymTerm.const 10) (SymTerm.const 0)
private def pt39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)
private def pt41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt40) (SymTerm.const 3))
private def pt42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt40) (SymTerm.const 3)
private def pt43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt42)
private def pt44 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt43) (SymTerm.const 11) (SymTerm.const 0)
private def pt45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt42)
private def pt46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt38) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt39) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt41) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt44) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt45) (SymTerm.const 10) (SymTerm.const 0)))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt46) (SymTerm.const 2)) (SymTerm.const 0)
private def pt48 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt45) (SymTerm.const 11) (SymTerm.const 0)
private def pt49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt37) (SymTerm.const 9) (SymTerm.const 0)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt39) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt41) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt44) (pt48))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt49) (SymTerm.const 2)) (SymTerm.const 0)
private def pt51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt38) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt39) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt41) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt43) (SymTerm.const 10) (SymTerm.const 0)) (pt48))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt51) (SymTerm.const 2)) (SymTerm.const 0)
private def pt53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 4294967296) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))

def dom_inact : AffDom := { xMax := 0, qMax := 1, nQ := 0, nC := 0, sumMax := 0, tQ := 0, tC := 1 }
def base_inact : List (SymTerm × SymVal) := dgBaseAtoms 8 132 false (SymVal.aff ⟨0, 0, 0, 0⟩) (SymVal.anyInt)
def shTop_inact : List SymTerm := [pt2, pt3, pt4, pt5, pt6, pt7, pt9, pt10, pt11]
def shLoop_inact : List SymTerm := [pt12, pt13, pt14, pt15, pt16, pt17, pt18, pt19, pt20, pt21, pt22, pt23, pt24, pt25, pt26, pt27, pt28, pt29, pt30, pt31, pt32, pt33, pt34, pt35, pt36, pt37, pt38, pt39, pt40, pt41, pt42, pt43, pt44, pt45, pt46, pt47, pt48, pt49, pt50, pt51, pt52, pt53]
def unroll_inact : List GroupUnrollSpec := [{ unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }]
def aff_inact : AffSpec := {
  ntid := 384,
  groups := [
  { threads := [0, 32, 64, 96],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [128, 160, 192, 224],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [288],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [320],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] },
  { threads := [352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      
    ] }
  ],
  objects := [
  { objId := 1146880, need := 32769, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147040, need := 32769, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1146960, need := 32769, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147120, need := 8, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147280, need := 8, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147200, need := 8, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1146920, need := 32769, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147080, need := 32769, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147000, need := 32769, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147160, need := 8, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147320, need := 8, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1147240, need := 8, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 },
  { objId := 1, need := 384, phases := ⟨0, 0, 1⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩], stepM := 1 },
  { objId := 41, need := 256, phases := ⟨0, 0, 0⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩], stepM := 1 }
  ]
}
theorem chkAll_inact : aff_inact.checkAll = true := by decide +kernel
theorem chkMatch_inact :
    checkDlfMatchesAffSpec summary aff_inact dom_inact tmapVals_inact base_inact shTop_inact shLoop_inact unroll_inact 64 = true := by decide +kernel
theorem chkInactNone : checkInactiveNoneMatchesAff summary aff_inact (dgActTerm 8) tmapVals_inact 64 = true := by decide +kernel

end DeepGEMM.sm90_bf16_gemm_impl.«a3e3a5db20».DLF
