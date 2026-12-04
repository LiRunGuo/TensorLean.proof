import DeepGEMM.sm90_fp8_gemm_1d2d_impl.a66a19d11f.Internal.DLF.Summary
import Reconstruct.DlfDrf.PipeBridge

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj1ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE0EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9_

namespace DeepGEMM.sm90_fp8_gemm_1d2d_impl.«a66a19d11f».DLF

def tmapVals_n1 : List (Nat × ℤ) := ([(64, 16384), (448, 512), (192, 16384)] : List (Nat × Nat)).map (fun x => (x.1, Int.ofNat x.2))

private def pt0 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.param 16 (PtxSem.Semantics.Width.w32))) (SymTerm.const 127)
private def pt1 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt0) (SymTerm.const 7)) (SymTerm.const 5)
private def pt2 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt   false   (PtxSem.Semantics.Width.w32)   false   (PtxSem.Semantics.Width.w64)   (PtxSem.Semantics.Width.w64)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) (SymTerm.const 132) (SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))))
private def pt3 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.max)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.div)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt   false   (PtxSem.Semantics.Width.w32)   false   (PtxSem.Semantics.Width.w64)   (PtxSem.Semantics.Width.w64)) (pt1)) (pt2)) (SymTerm.const 131)) (SymTerm.const 132))) (SymTerm.const 1)
private def pt4 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 16) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt3) (SymTerm.const 3))
private def pt5 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt3) (SymTerm.const 3)
private def pt6 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt5)
private def pt7 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt5)
private def pt8 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt7) (SymTerm.const 5) (SymTerm.const 0)
private def pt9 : SymTerm := SymTerm.app1 (PtxSem.Symbolic.Fn1.pnot) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.ge)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.sreg (PtxSem.Semantics.SReg.ctaidX))) (pt1))
private def pt10 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt4) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt6) (SymTerm.const 6) (SymTerm.const 0)) (pt8))) (SymTerm.const 0)
private def pt11 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt6) (SymTerm.const 5) (SymTerm.const 0)
private def pt12 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt4) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt11) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt7) (SymTerm.const 6) (SymTerm.const 0)))) (SymTerm.const 0)
private def pt13 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt4) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt11) (pt8))) (SymTerm.const 0)
private def pt14 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.max)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.div)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app1 (PtxSem.Symbolic.Fn1.cvt   false   (PtxSem.Semantics.Width.w32)   false   (PtxSem.Semantics.Width.w64)   (PtxSem.Semantics.Width.w64)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (pt0) (SymTerm.const 2)) (SymTerm.const 1073741792))) (pt2)) (SymTerm.const 131)) (SymTerm.const 132))) (SymTerm.const 1)
private def pt15 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 16) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt14) (SymTerm.const 3))
private def pt16 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt14) (SymTerm.const 3)
private def pt17 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt16)
private def pt18 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt16)
private def pt19 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt18) (SymTerm.const 5) (SymTerm.const 0)
private def pt20 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt15) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt17) (SymTerm.const 6) (SymTerm.const 0)) (pt19))) (SymTerm.const 0)
private def pt21 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt17) (SymTerm.const 5) (SymTerm.const 0)
private def pt22 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt15) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt21) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt18) (SymTerm.const 6) (SymTerm.const 0)))) (SymTerm.const 0)
private def pt23 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt15) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt21) (pt19))) (SymTerm.const 0)
private def pt24 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt9) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt14))
private def pt25 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.rem)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.mulLo)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 2)) (SymTerm.const 6)
private def pt26 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt27 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3)
private def pt28 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt26) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt27) (SymTerm.const 0))
private def pt29 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 16) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 3))
private def pt30 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt27)
private def pt31 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt27)
private def pt32 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt31) (SymTerm.const 5) (SymTerm.const 0)
private def pt33 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt29) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt30) (SymTerm.const 6) (SymTerm.const 0)) (pt32))
private def pt34 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt26) (pt33) (SymTerm.const 0)) (SymTerm.const 1)
private def pt35 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt34) (SymTerm.const 2)) (SymTerm.const 0)
private def pt36 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt26) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt27) (SymTerm.const 1))
private def pt37 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.pbin (PtxSem.Semantics.PBin.and)) (pt26) (SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (pt27) (SymTerm.const 2))
private def pt38 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt30) (SymTerm.const 5) (SymTerm.const 0)
private def pt39 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt29) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt38) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt31) (SymTerm.const 6) (SymTerm.const 0)))
private def pt40 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt26) (pt39) (SymTerm.const 0)) (SymTerm.const 1)
private def pt41 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt40) (SymTerm.const 2)) (SymTerm.const 0)
private def pt42 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt29) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt38) (pt32))
private def pt43 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt26) (pt42) (SymTerm.const 0)) (SymTerm.const 1)
private def pt44 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt43) (SymTerm.const 2)) (SymTerm.const 0)
private def pt45 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 32) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt46 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 2) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt47 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt46) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt26) (SymTerm.const 1) (SymTerm.const 0))
private def pt48 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt49 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.le)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))
private def pt50 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.var (PtxSem.Symbolic.Var.iter 0)) (SymTerm.const 1)
private def pt51 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 16) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.ediv) (PtxSem.Symbolic.ZTy.int)) (pt50) (SymTerm.const 3))
private def pt52 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt50) (SymTerm.const 3)
private def pt53 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 0) (pt52)
private def pt54 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt53) (SymTerm.const 5) (SymTerm.const 0)
private def pt55 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.lt)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.const 1) (pt52)
private def pt56 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt55) (SymTerm.const 5) (SymTerm.const 0)
private def pt57 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt48) (SymTerm.const 5) (SymTerm.const 0)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt51) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt54) (pt56))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt58 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt57) (SymTerm.const 2)) (SymTerm.const 0)
private def pt59 : SymTerm := SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt48) (SymTerm.const 4) (SymTerm.const 0)
private def pt60 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt59) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt51) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt53) (SymTerm.const 6) (SymTerm.const 0)) (pt56))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt61 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt60) (SymTerm.const 2)) (SymTerm.const 0)
private def pt62 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.sub) (PtxSem.Symbolic.ZTy.int)) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt59) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt49) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt51) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.add) (PtxSem.Symbolic.ZTy.int)) (pt54) (SymTerm.app3 (PtxSem.Symbolic.Fn3.selp) (pt55) (SymTerm.const 6) (SymTerm.const 0)))) (SymTerm.const 0))) (SymTerm.const 1)
private def pt63 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) (SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.emod) (PtxSem.Symbolic.ZTy.int)) (pt62) (SymTerm.const 2)) (SymTerm.const 0)
private def pt64 : SymTerm := SymTerm.app2 (PtxSem.Symbolic.Fn2.zbin (PtxSem.Symbolic.ZBin.mul) (PtxSem.Symbolic.ZTy.int)) (SymTerm.const 4294967296) (SymTerm.var (PtxSem.Symbolic.Var.iter 0))

def dom_n1 : AffDom := { xMax := 0, qMax := 1, nQ := 0, nC := 1, sumMax := 1, tQ := 0, tC := 1 }
def base_n1 : List (SymTerm × SymVal) := dgBaseAtoms 16 132 true (SymVal.aff ⟨0, 0, 0, 1⟩) (SymVal.aff ⟨0, 0, 0, 1⟩)
def shTop_n1 : List SymTerm := [pt4, pt5, pt6, pt7, pt8, pt10, pt11, pt12, pt13, pt15, pt16, pt17, pt18, pt19, pt20, pt21, pt22, pt23, pt24]
def shLoop_n1 : List SymTerm := [pt25, pt26, pt27, pt28, pt29, pt30, pt31, pt32, pt33, pt34, pt35, pt36, pt37, pt38, pt39, pt40, pt41, pt42, pt43, pt44, pt45, pt46, pt47, pt48, pt49, pt50, pt51, pt52, pt53, pt54, pt55, pt56, pt57, pt58, pt59, pt60, pt61, pt62, pt63, pt64]
def unroll_n1 : List GroupUnrollSpec := [{ unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }, { unrollP := 1, tailCount := 0 }]
def aff_n1 : AffSpec := {
  ntid := 384,
  groups := [
  { threads := [0, 32, 64, 96],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 41 1 ⟨0, 0, 0⟩ ⟨0, 0, 2⟩,
      .waitRound 41 ⟨0, 0, 0⟩ ⟨0, 0, 3⟩,
      .waitParity 1162880 0 ⟨0, 0, 0⟩ ⟨0, 0, 8⟩,
      .wgIssue 0 ⟨0, 0, 0⟩ ⟨0, 0, 9⟩,
      .wgWait 0 ⟨0, 0, 0⟩ ⟨0, 0, 10⟩,
      .contrib 1163120 1 ⟨0, 0, 0⟩ ⟨0, 0, 11⟩,
      .waitParity 1162920 0 ⟨0, 0, 0⟩ ⟨0, 0, 13⟩,
      .wgIssue 0 ⟨0, 0, 1⟩ ⟨0, 0, 14⟩,
      .wgWait 0 ⟨0, 0, 1⟩ ⟨0, 0, 15⟩,
      .contrib 1163160 1 ⟨0, 0, 0⟩ ⟨0, 0, 16⟩,
      .waitParity 1162960 0 ⟨0, 0, 0⟩ ⟨0, 0, 18⟩,
      .wgIssue 0 ⟨0, 0, 2⟩ ⟨0, 0, 19⟩,
      .wgWait 0 ⟨0, 0, 2⟩ ⟨0, 0, 20⟩,
      .contrib 1163200 1 ⟨0, 0, 0⟩ ⟨0, 0, 21⟩,
      .waitParity 1163000 0 ⟨0, 0, 0⟩ ⟨0, 0, 23⟩,
      .wgIssue 0 ⟨0, 0, 3⟩ ⟨0, 0, 24⟩,
      .wgWait 0 ⟨0, 0, 3⟩ ⟨0, 0, 25⟩,
      .contrib 1163240 1 ⟨0, 0, 0⟩ ⟨0, 0, 26⟩,
      .waitParity 1163040 0 ⟨0, 0, 0⟩ ⟨0, 0, 28⟩,
      .wgIssue 0 ⟨0, 0, 4⟩ ⟨0, 0, 29⟩,
      .wgWait 0 ⟨0, 0, 4⟩ ⟨0, 0, 30⟩,
      .contrib 1163280 1 ⟨0, 0, 0⟩ ⟨0, 0, 31⟩,
      .waitParity 1163080 0 ⟨0, 0, 0⟩ ⟨0, 0, 33⟩,
      .wgIssue 0 ⟨0, 0, 5⟩ ⟨0, 0, 34⟩,
      .wgWait 0 ⟨0, 0, 5⟩ ⟨0, 0, 35⟩,
      .contrib 1163320 1 ⟨0, 0, 0⟩ ⟨0, 0, 36⟩,
      .waitParity 1162880 0 ⟨0, 0, 1⟩ ⟨0, 0, 38⟩,
      .wgIssue 0 ⟨0, 0, 6⟩ ⟨0, 0, 39⟩,
      .wgWait 0 ⟨0, 0, 6⟩ ⟨0, 0, 40⟩,
      .contrib 1163120 1 ⟨0, 0, 1⟩ ⟨0, 0, 41⟩,
      .waitParity 1162920 0 ⟨0, 0, 1⟩ ⟨0, 0, 43⟩,
      .wgIssue 0 ⟨0, 0, 7⟩ ⟨0, 0, 44⟩,
      .wgWait 0 ⟨0, 0, 7⟩ ⟨0, 0, 45⟩,
      .contrib 1163160 1 ⟨0, 0, 1⟩ ⟨0, 0, 46⟩,
      .waitParity 1162960 0 ⟨0, 0, 1⟩ ⟨0, 0, 48⟩,
      .wgIssue 0 ⟨0, 0, 8⟩ ⟨0, 0, 49⟩,
      .wgWait 0 ⟨0, 0, 8⟩ ⟨0, 0, 50⟩,
      .contrib 1163200 1 ⟨0, 0, 1⟩ ⟨0, 0, 51⟩,
      .waitParity 1163000 0 ⟨0, 0, 1⟩ ⟨0, 0, 53⟩,
      .wgIssue 0 ⟨0, 0, 9⟩ ⟨0, 0, 54⟩,
      .wgWait 0 ⟨0, 0, 9⟩ ⟨0, 0, 55⟩,
      .contrib 1163240 1 ⟨0, 0, 1⟩ ⟨0, 0, 56⟩,
      .waitParity 1163040 0 ⟨0, 0, 1⟩ ⟨0, 0, 58⟩,
      .wgIssue 0 ⟨0, 0, 10⟩ ⟨0, 0, 59⟩,
      .wgWait 0 ⟨0, 0, 10⟩ ⟨0, 0, 60⟩,
      .contrib 1163280 1 ⟨0, 0, 1⟩ ⟨0, 0, 61⟩,
      .waitParity 1163080 0 ⟨0, 0, 1⟩ ⟨0, 0, 63⟩,
      .wgIssue 0 ⟨0, 0, 11⟩ ⟨0, 0, 64⟩,
      .wgWait 0 ⟨0, 0, 11⟩ ⟨0, 0, 65⟩,
      .contrib 1163320 1 ⟨0, 0, 1⟩ ⟨0, 0, 66⟩,
      .waitParity 1162880 0 ⟨0, 0, 2⟩ ⟨0, 0, 68⟩,
      .wgIssue 0 ⟨0, 0, 12⟩ ⟨0, 0, 69⟩,
      .wgWait 0 ⟨0, 0, 12⟩ ⟨0, 0, 70⟩,
      .contrib 1163120 1 ⟨0, 0, 2⟩ ⟨0, 0, 71⟩,
      .waitParity 1162920 0 ⟨0, 0, 2⟩ ⟨0, 0, 73⟩,
      .wgIssue 0 ⟨0, 0, 13⟩ ⟨0, 0, 74⟩,
      .wgWait 0 ⟨0, 0, 13⟩ ⟨0, 0, 75⟩,
      .contrib 1163160 1 ⟨0, 0, 2⟩ ⟨0, 0, 76⟩,
      .waitParity 1162960 0 ⟨0, 0, 2⟩ ⟨0, 0, 78⟩,
      .wgIssue 0 ⟨0, 0, 14⟩ ⟨0, 0, 79⟩,
      .wgWait 0 ⟨0, 0, 14⟩ ⟨0, 0, 80⟩,
      .contrib 1163200 1 ⟨0, 0, 2⟩ ⟨0, 0, 81⟩,
      .waitParity 1163000 0 ⟨0, 0, 2⟩ ⟨0, 0, 83⟩,
      .wgIssue 0 ⟨0, 0, 15⟩ ⟨0, 0, 84⟩,
      .wgWait 0 ⟨0, 0, 15⟩ ⟨0, 0, 85⟩,
      .contrib 1163240 1 ⟨0, 0, 2⟩ ⟨0, 0, 86⟩,
      .waitParity 1163040 0 ⟨0, 0, 2⟩ ⟨0, 0, 88⟩,
      .wgIssue 0 ⟨0, 0, 16⟩ ⟨0, 0, 89⟩,
      .wgWait 0 ⟨0, 0, 16⟩ ⟨0, 0, 90⟩,
      .contrib 1163280 1 ⟨0, 0, 2⟩ ⟨0, 0, 91⟩,
      .waitParity 1163080 0 ⟨0, 0, 2⟩ ⟨0, 0, 93⟩,
      .wgIssue 0 ⟨0, 0, 17⟩ ⟨0, 0, 94⟩,
      .wgWait 0 ⟨0, 0, 17⟩ ⟨0, 0, 95⟩,
      .contrib 1163320 1 ⟨0, 0, 2⟩ ⟨0, 0, 96⟩,
      .waitParity 1162880 0 ⟨0, 0, 3⟩ ⟨0, 0, 98⟩,
      .wgIssue 0 ⟨0, 0, 18⟩ ⟨0, 0, 99⟩,
      .wgWait 0 ⟨0, 0, 18⟩ ⟨0, 0, 100⟩,
      .contrib 1163120 1 ⟨0, 0, 3⟩ ⟨0, 0, 101⟩,
      .waitParity 1162920 0 ⟨0, 0, 3⟩ ⟨0, 0, 103⟩,
      .wgIssue 0 ⟨0, 0, 19⟩ ⟨0, 0, 104⟩,
      .wgWait 0 ⟨0, 0, 19⟩ ⟨0, 0, 105⟩,
      .contrib 1163160 1 ⟨0, 0, 3⟩ ⟨0, 0, 106⟩,
      .waitParity 1162960 0 ⟨0, 0, 3⟩ ⟨0, 0, 108⟩,
      .wgIssue 0 ⟨0, 0, 20⟩ ⟨0, 0, 109⟩,
      .wgWait 0 ⟨0, 0, 20⟩ ⟨0, 0, 110⟩,
      .contrib 1163200 1 ⟨0, 0, 3⟩ ⟨0, 0, 111⟩,
      .waitParity 1163000 0 ⟨0, 0, 3⟩ ⟨0, 0, 113⟩,
      .wgIssue 0 ⟨0, 0, 21⟩ ⟨0, 0, 114⟩,
      .wgWait 0 ⟨0, 0, 21⟩ ⟨0, 0, 115⟩,
      .contrib 1163240 1 ⟨0, 0, 3⟩ ⟨0, 0, 116⟩,
      .waitParity 1163040 0 ⟨0, 0, 3⟩ ⟨0, 0, 118⟩,
      .wgIssue 0 ⟨0, 0, 22⟩ ⟨0, 0, 119⟩,
      .wgWait 0 ⟨0, 0, 22⟩ ⟨0, 0, 120⟩,
      .contrib 1163280 1 ⟨0, 0, 3⟩ ⟨0, 0, 121⟩,
      .waitParity 1163080 0 ⟨0, 0, 3⟩ ⟨0, 0, 123⟩,
      .wgIssue 0 ⟨0, 0, 23⟩ ⟨0, 0, 124⟩,
      .wgWait 0 ⟨0, 0, 23⟩ ⟨0, 0, 125⟩,
      .contrib 1163320 1 ⟨0, 0, 3⟩ ⟨0, 0, 126⟩,
      .waitParity 1162880 0 ⟨0, 0, 4⟩ ⟨0, 0, 128⟩,
      .wgIssue 0 ⟨0, 0, 24⟩ ⟨0, 0, 129⟩,
      .wgWait 0 ⟨0, 0, 24⟩ ⟨0, 0, 130⟩,
      .contrib 1163120 1 ⟨0, 0, 4⟩ ⟨0, 0, 131⟩,
      .waitParity 1162920 0 ⟨0, 0, 4⟩ ⟨0, 0, 133⟩,
      .wgIssue 0 ⟨0, 0, 25⟩ ⟨0, 0, 134⟩,
      .wgWait 0 ⟨0, 0, 25⟩ ⟨0, 0, 135⟩,
      .contrib 1163160 1 ⟨0, 0, 4⟩ ⟨0, 0, 136⟩,
      .waitParity 1162960 0 ⟨0, 0, 4⟩ ⟨0, 0, 138⟩,
      .wgIssue 0 ⟨0, 0, 26⟩ ⟨0, 0, 139⟩,
      .wgWait 0 ⟨0, 0, 26⟩ ⟨0, 0, 140⟩,
      .contrib 1163200 1 ⟨0, 0, 4⟩ ⟨0, 0, 141⟩,
      .waitParity 1163000 0 ⟨0, 0, 4⟩ ⟨0, 0, 143⟩,
      .wgIssue 0 ⟨0, 0, 27⟩ ⟨0, 0, 144⟩,
      .wgWait 0 ⟨0, 0, 27⟩ ⟨0, 0, 145⟩,
      .contrib 1163240 1 ⟨0, 0, 4⟩ ⟨0, 0, 146⟩,
      .waitParity 1163040 0 ⟨0, 0, 4⟩ ⟨0, 0, 148⟩,
      .wgIssue 0 ⟨0, 0, 28⟩ ⟨0, 0, 149⟩,
      .wgWait 0 ⟨0, 0, 28⟩ ⟨0, 0, 150⟩,
      .contrib 1163280 1 ⟨0, 0, 4⟩ ⟨0, 0, 151⟩,
      .waitParity 1163080 0 ⟨0, 0, 4⟩ ⟨0, 0, 153⟩,
      .wgIssue 0 ⟨0, 0, 29⟩ ⟨0, 0, 154⟩,
      .wgWait 0 ⟨0, 0, 29⟩ ⟨0, 0, 155⟩,
      .contrib 1163320 1 ⟨0, 0, 4⟩ ⟨0, 0, 156⟩,
      .waitParity 1162880 0 ⟨0, 0, 5⟩ ⟨0, 0, 158⟩,
      .wgIssue 0 ⟨0, 0, 30⟩ ⟨0, 0, 159⟩,
      .wgWait 0 ⟨0, 0, 30⟩ ⟨0, 0, 160⟩,
      .contrib 1163120 1 ⟨0, 0, 5⟩ ⟨0, 0, 161⟩,
      .waitParity 1162920 0 ⟨0, 0, 5⟩ ⟨0, 0, 163⟩,
      .wgIssue 0 ⟨0, 0, 31⟩ ⟨0, 0, 164⟩,
      .wgWait 0 ⟨0, 0, 31⟩ ⟨0, 0, 165⟩,
      .contrib 1163160 1 ⟨0, 0, 5⟩ ⟨0, 0, 166⟩,
      .contrib 46 1 ⟨0, 0, 0⟩ ⟨0, 0, 167⟩,
      .waitRound 46 ⟨0, 0, 0⟩ ⟨0, 0, 168⟩,
      .contrib 46 1 ⟨0, 0, 1⟩ ⟨0, 0, 169⟩,
      .waitRound 46 ⟨0, 0, 1⟩ ⟨0, 0, 170⟩
    ] },
  { threads := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 41 1 ⟨0, 0, 0⟩ ⟨0, 0, 2⟩,
      .waitRound 41 ⟨0, 0, 0⟩ ⟨0, 0, 3⟩,
      .waitParity 1162880 0 ⟨0, 0, 0⟩ ⟨0, 0, 8⟩,
      .wgIssue 0 ⟨0, 0, 0⟩ ⟨0, 0, 9⟩,
      .wgWait 0 ⟨0, 0, 0⟩ ⟨0, 0, 10⟩,
      .waitParity 1162920 0 ⟨0, 0, 0⟩ ⟨0, 0, 13⟩,
      .wgIssue 0 ⟨0, 0, 1⟩ ⟨0, 0, 14⟩,
      .wgWait 0 ⟨0, 0, 1⟩ ⟨0, 0, 15⟩,
      .waitParity 1162960 0 ⟨0, 0, 0⟩ ⟨0, 0, 18⟩,
      .wgIssue 0 ⟨0, 0, 2⟩ ⟨0, 0, 19⟩,
      .wgWait 0 ⟨0, 0, 2⟩ ⟨0, 0, 20⟩,
      .waitParity 1163000 0 ⟨0, 0, 0⟩ ⟨0, 0, 23⟩,
      .wgIssue 0 ⟨0, 0, 3⟩ ⟨0, 0, 24⟩,
      .wgWait 0 ⟨0, 0, 3⟩ ⟨0, 0, 25⟩,
      .waitParity 1163040 0 ⟨0, 0, 0⟩ ⟨0, 0, 28⟩,
      .wgIssue 0 ⟨0, 0, 4⟩ ⟨0, 0, 29⟩,
      .wgWait 0 ⟨0, 0, 4⟩ ⟨0, 0, 30⟩,
      .waitParity 1163080 0 ⟨0, 0, 0⟩ ⟨0, 0, 33⟩,
      .wgIssue 0 ⟨0, 0, 5⟩ ⟨0, 0, 34⟩,
      .wgWait 0 ⟨0, 0, 5⟩ ⟨0, 0, 35⟩,
      .waitParity 1162880 0 ⟨0, 0, 1⟩ ⟨0, 0, 38⟩,
      .wgIssue 0 ⟨0, 0, 6⟩ ⟨0, 0, 39⟩,
      .wgWait 0 ⟨0, 0, 6⟩ ⟨0, 0, 40⟩,
      .waitParity 1162920 0 ⟨0, 0, 1⟩ ⟨0, 0, 43⟩,
      .wgIssue 0 ⟨0, 0, 7⟩ ⟨0, 0, 44⟩,
      .wgWait 0 ⟨0, 0, 7⟩ ⟨0, 0, 45⟩,
      .waitParity 1162960 0 ⟨0, 0, 1⟩ ⟨0, 0, 48⟩,
      .wgIssue 0 ⟨0, 0, 8⟩ ⟨0, 0, 49⟩,
      .wgWait 0 ⟨0, 0, 8⟩ ⟨0, 0, 50⟩,
      .waitParity 1163000 0 ⟨0, 0, 1⟩ ⟨0, 0, 53⟩,
      .wgIssue 0 ⟨0, 0, 9⟩ ⟨0, 0, 54⟩,
      .wgWait 0 ⟨0, 0, 9⟩ ⟨0, 0, 55⟩,
      .waitParity 1163040 0 ⟨0, 0, 1⟩ ⟨0, 0, 58⟩,
      .wgIssue 0 ⟨0, 0, 10⟩ ⟨0, 0, 59⟩,
      .wgWait 0 ⟨0, 0, 10⟩ ⟨0, 0, 60⟩,
      .waitParity 1163080 0 ⟨0, 0, 1⟩ ⟨0, 0, 63⟩,
      .wgIssue 0 ⟨0, 0, 11⟩ ⟨0, 0, 64⟩,
      .wgWait 0 ⟨0, 0, 11⟩ ⟨0, 0, 65⟩,
      .waitParity 1162880 0 ⟨0, 0, 2⟩ ⟨0, 0, 68⟩,
      .wgIssue 0 ⟨0, 0, 12⟩ ⟨0, 0, 69⟩,
      .wgWait 0 ⟨0, 0, 12⟩ ⟨0, 0, 70⟩,
      .waitParity 1162920 0 ⟨0, 0, 2⟩ ⟨0, 0, 73⟩,
      .wgIssue 0 ⟨0, 0, 13⟩ ⟨0, 0, 74⟩,
      .wgWait 0 ⟨0, 0, 13⟩ ⟨0, 0, 75⟩,
      .waitParity 1162960 0 ⟨0, 0, 2⟩ ⟨0, 0, 78⟩,
      .wgIssue 0 ⟨0, 0, 14⟩ ⟨0, 0, 79⟩,
      .wgWait 0 ⟨0, 0, 14⟩ ⟨0, 0, 80⟩,
      .waitParity 1163000 0 ⟨0, 0, 2⟩ ⟨0, 0, 83⟩,
      .wgIssue 0 ⟨0, 0, 15⟩ ⟨0, 0, 84⟩,
      .wgWait 0 ⟨0, 0, 15⟩ ⟨0, 0, 85⟩,
      .waitParity 1163040 0 ⟨0, 0, 2⟩ ⟨0, 0, 88⟩,
      .wgIssue 0 ⟨0, 0, 16⟩ ⟨0, 0, 89⟩,
      .wgWait 0 ⟨0, 0, 16⟩ ⟨0, 0, 90⟩,
      .waitParity 1163080 0 ⟨0, 0, 2⟩ ⟨0, 0, 93⟩,
      .wgIssue 0 ⟨0, 0, 17⟩ ⟨0, 0, 94⟩,
      .wgWait 0 ⟨0, 0, 17⟩ ⟨0, 0, 95⟩,
      .waitParity 1162880 0 ⟨0, 0, 3⟩ ⟨0, 0, 98⟩,
      .wgIssue 0 ⟨0, 0, 18⟩ ⟨0, 0, 99⟩,
      .wgWait 0 ⟨0, 0, 18⟩ ⟨0, 0, 100⟩,
      .waitParity 1162920 0 ⟨0, 0, 3⟩ ⟨0, 0, 103⟩,
      .wgIssue 0 ⟨0, 0, 19⟩ ⟨0, 0, 104⟩,
      .wgWait 0 ⟨0, 0, 19⟩ ⟨0, 0, 105⟩,
      .waitParity 1162960 0 ⟨0, 0, 3⟩ ⟨0, 0, 108⟩,
      .wgIssue 0 ⟨0, 0, 20⟩ ⟨0, 0, 109⟩,
      .wgWait 0 ⟨0, 0, 20⟩ ⟨0, 0, 110⟩,
      .waitParity 1163000 0 ⟨0, 0, 3⟩ ⟨0, 0, 113⟩,
      .wgIssue 0 ⟨0, 0, 21⟩ ⟨0, 0, 114⟩,
      .wgWait 0 ⟨0, 0, 21⟩ ⟨0, 0, 115⟩,
      .waitParity 1163040 0 ⟨0, 0, 3⟩ ⟨0, 0, 118⟩,
      .wgIssue 0 ⟨0, 0, 22⟩ ⟨0, 0, 119⟩,
      .wgWait 0 ⟨0, 0, 22⟩ ⟨0, 0, 120⟩,
      .waitParity 1163080 0 ⟨0, 0, 3⟩ ⟨0, 0, 123⟩,
      .wgIssue 0 ⟨0, 0, 23⟩ ⟨0, 0, 124⟩,
      .wgWait 0 ⟨0, 0, 23⟩ ⟨0, 0, 125⟩,
      .waitParity 1162880 0 ⟨0, 0, 4⟩ ⟨0, 0, 128⟩,
      .wgIssue 0 ⟨0, 0, 24⟩ ⟨0, 0, 129⟩,
      .wgWait 0 ⟨0, 0, 24⟩ ⟨0, 0, 130⟩,
      .waitParity 1162920 0 ⟨0, 0, 4⟩ ⟨0, 0, 133⟩,
      .wgIssue 0 ⟨0, 0, 25⟩ ⟨0, 0, 134⟩,
      .wgWait 0 ⟨0, 0, 25⟩ ⟨0, 0, 135⟩,
      .waitParity 1162960 0 ⟨0, 0, 4⟩ ⟨0, 0, 138⟩,
      .wgIssue 0 ⟨0, 0, 26⟩ ⟨0, 0, 139⟩,
      .wgWait 0 ⟨0, 0, 26⟩ ⟨0, 0, 140⟩,
      .waitParity 1163000 0 ⟨0, 0, 4⟩ ⟨0, 0, 143⟩,
      .wgIssue 0 ⟨0, 0, 27⟩ ⟨0, 0, 144⟩,
      .wgWait 0 ⟨0, 0, 27⟩ ⟨0, 0, 145⟩,
      .waitParity 1163040 0 ⟨0, 0, 4⟩ ⟨0, 0, 148⟩,
      .wgIssue 0 ⟨0, 0, 28⟩ ⟨0, 0, 149⟩,
      .wgWait 0 ⟨0, 0, 28⟩ ⟨0, 0, 150⟩,
      .waitParity 1163080 0 ⟨0, 0, 4⟩ ⟨0, 0, 153⟩,
      .wgIssue 0 ⟨0, 0, 29⟩ ⟨0, 0, 154⟩,
      .wgWait 0 ⟨0, 0, 29⟩ ⟨0, 0, 155⟩,
      .waitParity 1162880 0 ⟨0, 0, 5⟩ ⟨0, 0, 158⟩,
      .wgIssue 0 ⟨0, 0, 30⟩ ⟨0, 0, 159⟩,
      .wgWait 0 ⟨0, 0, 30⟩ ⟨0, 0, 160⟩,
      .waitParity 1162920 0 ⟨0, 0, 5⟩ ⟨0, 0, 163⟩,
      .wgIssue 0 ⟨0, 0, 31⟩ ⟨0, 0, 164⟩,
      .wgWait 0 ⟨0, 0, 31⟩ ⟨0, 0, 165⟩,
      .contrib 46 1 ⟨0, 0, 0⟩ ⟨0, 0, 166⟩,
      .waitRound 46 ⟨0, 0, 0⟩ ⟨0, 0, 168⟩,
      .contrib 46 1 ⟨0, 0, 1⟩ ⟨0, 0, 169⟩,
      .waitRound 46 ⟨0, 0, 1⟩ ⟨0, 0, 170⟩
    ] },
  { threads := [128, 160, 192, 224],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 41 1 ⟨0, 0, 0⟩ ⟨0, 0, 2⟩,
      .waitRound 41 ⟨0, 0, 0⟩ ⟨0, 0, 3⟩,
      .waitParity 1162880 0 ⟨0, 0, 0⟩ ⟨0, 0, 8⟩,
      .wgIssue 1 ⟨0, 0, 0⟩ ⟨0, 0, 9⟩,
      .wgWait 1 ⟨0, 0, 0⟩ ⟨0, 0, 10⟩,
      .contrib 1163120 1 ⟨0, 0, 0⟩ ⟨0, 0, 11⟩,
      .waitParity 1162920 0 ⟨0, 0, 0⟩ ⟨0, 0, 13⟩,
      .wgIssue 1 ⟨0, 0, 1⟩ ⟨0, 0, 14⟩,
      .wgWait 1 ⟨0, 0, 1⟩ ⟨0, 0, 15⟩,
      .contrib 1163160 1 ⟨0, 0, 0⟩ ⟨0, 0, 16⟩,
      .waitParity 1162960 0 ⟨0, 0, 0⟩ ⟨0, 0, 18⟩,
      .wgIssue 1 ⟨0, 0, 2⟩ ⟨0, 0, 19⟩,
      .wgWait 1 ⟨0, 0, 2⟩ ⟨0, 0, 20⟩,
      .contrib 1163200 1 ⟨0, 0, 0⟩ ⟨0, 0, 21⟩,
      .waitParity 1163000 0 ⟨0, 0, 0⟩ ⟨0, 0, 23⟩,
      .wgIssue 1 ⟨0, 0, 3⟩ ⟨0, 0, 24⟩,
      .wgWait 1 ⟨0, 0, 3⟩ ⟨0, 0, 25⟩,
      .contrib 1163240 1 ⟨0, 0, 0⟩ ⟨0, 0, 26⟩,
      .waitParity 1163040 0 ⟨0, 0, 0⟩ ⟨0, 0, 28⟩,
      .wgIssue 1 ⟨0, 0, 4⟩ ⟨0, 0, 29⟩,
      .wgWait 1 ⟨0, 0, 4⟩ ⟨0, 0, 30⟩,
      .contrib 1163280 1 ⟨0, 0, 0⟩ ⟨0, 0, 31⟩,
      .waitParity 1163080 0 ⟨0, 0, 0⟩ ⟨0, 0, 33⟩,
      .wgIssue 1 ⟨0, 0, 5⟩ ⟨0, 0, 34⟩,
      .wgWait 1 ⟨0, 0, 5⟩ ⟨0, 0, 35⟩,
      .contrib 1163320 1 ⟨0, 0, 0⟩ ⟨0, 0, 36⟩,
      .waitParity 1162880 0 ⟨0, 0, 1⟩ ⟨0, 0, 38⟩,
      .wgIssue 1 ⟨0, 0, 6⟩ ⟨0, 0, 39⟩,
      .wgWait 1 ⟨0, 0, 6⟩ ⟨0, 0, 40⟩,
      .contrib 1163120 1 ⟨0, 0, 1⟩ ⟨0, 0, 41⟩,
      .waitParity 1162920 0 ⟨0, 0, 1⟩ ⟨0, 0, 43⟩,
      .wgIssue 1 ⟨0, 0, 7⟩ ⟨0, 0, 44⟩,
      .wgWait 1 ⟨0, 0, 7⟩ ⟨0, 0, 45⟩,
      .contrib 1163160 1 ⟨0, 0, 1⟩ ⟨0, 0, 46⟩,
      .waitParity 1162960 0 ⟨0, 0, 1⟩ ⟨0, 0, 48⟩,
      .wgIssue 1 ⟨0, 0, 8⟩ ⟨0, 0, 49⟩,
      .wgWait 1 ⟨0, 0, 8⟩ ⟨0, 0, 50⟩,
      .contrib 1163200 1 ⟨0, 0, 1⟩ ⟨0, 0, 51⟩,
      .waitParity 1163000 0 ⟨0, 0, 1⟩ ⟨0, 0, 53⟩,
      .wgIssue 1 ⟨0, 0, 9⟩ ⟨0, 0, 54⟩,
      .wgWait 1 ⟨0, 0, 9⟩ ⟨0, 0, 55⟩,
      .contrib 1163240 1 ⟨0, 0, 1⟩ ⟨0, 0, 56⟩,
      .waitParity 1163040 0 ⟨0, 0, 1⟩ ⟨0, 0, 58⟩,
      .wgIssue 1 ⟨0, 0, 10⟩ ⟨0, 0, 59⟩,
      .wgWait 1 ⟨0, 0, 10⟩ ⟨0, 0, 60⟩,
      .contrib 1163280 1 ⟨0, 0, 1⟩ ⟨0, 0, 61⟩,
      .waitParity 1163080 0 ⟨0, 0, 1⟩ ⟨0, 0, 63⟩,
      .wgIssue 1 ⟨0, 0, 11⟩ ⟨0, 0, 64⟩,
      .wgWait 1 ⟨0, 0, 11⟩ ⟨0, 0, 65⟩,
      .contrib 1163320 1 ⟨0, 0, 1⟩ ⟨0, 0, 66⟩,
      .waitParity 1162880 0 ⟨0, 0, 2⟩ ⟨0, 0, 68⟩,
      .wgIssue 1 ⟨0, 0, 12⟩ ⟨0, 0, 69⟩,
      .wgWait 1 ⟨0, 0, 12⟩ ⟨0, 0, 70⟩,
      .contrib 1163120 1 ⟨0, 0, 2⟩ ⟨0, 0, 71⟩,
      .waitParity 1162920 0 ⟨0, 0, 2⟩ ⟨0, 0, 73⟩,
      .wgIssue 1 ⟨0, 0, 13⟩ ⟨0, 0, 74⟩,
      .wgWait 1 ⟨0, 0, 13⟩ ⟨0, 0, 75⟩,
      .contrib 1163160 1 ⟨0, 0, 2⟩ ⟨0, 0, 76⟩,
      .waitParity 1162960 0 ⟨0, 0, 2⟩ ⟨0, 0, 78⟩,
      .wgIssue 1 ⟨0, 0, 14⟩ ⟨0, 0, 79⟩,
      .wgWait 1 ⟨0, 0, 14⟩ ⟨0, 0, 80⟩,
      .contrib 1163200 1 ⟨0, 0, 2⟩ ⟨0, 0, 81⟩,
      .waitParity 1163000 0 ⟨0, 0, 2⟩ ⟨0, 0, 83⟩,
      .wgIssue 1 ⟨0, 0, 15⟩ ⟨0, 0, 84⟩,
      .wgWait 1 ⟨0, 0, 15⟩ ⟨0, 0, 85⟩,
      .contrib 1163240 1 ⟨0, 0, 2⟩ ⟨0, 0, 86⟩,
      .waitParity 1163040 0 ⟨0, 0, 2⟩ ⟨0, 0, 88⟩,
      .wgIssue 1 ⟨0, 0, 16⟩ ⟨0, 0, 89⟩,
      .wgWait 1 ⟨0, 0, 16⟩ ⟨0, 0, 90⟩,
      .contrib 1163280 1 ⟨0, 0, 2⟩ ⟨0, 0, 91⟩,
      .waitParity 1163080 0 ⟨0, 0, 2⟩ ⟨0, 0, 93⟩,
      .wgIssue 1 ⟨0, 0, 17⟩ ⟨0, 0, 94⟩,
      .wgWait 1 ⟨0, 0, 17⟩ ⟨0, 0, 95⟩,
      .contrib 1163320 1 ⟨0, 0, 2⟩ ⟨0, 0, 96⟩,
      .waitParity 1162880 0 ⟨0, 0, 3⟩ ⟨0, 0, 98⟩,
      .wgIssue 1 ⟨0, 0, 18⟩ ⟨0, 0, 99⟩,
      .wgWait 1 ⟨0, 0, 18⟩ ⟨0, 0, 100⟩,
      .contrib 1163120 1 ⟨0, 0, 3⟩ ⟨0, 0, 101⟩,
      .waitParity 1162920 0 ⟨0, 0, 3⟩ ⟨0, 0, 103⟩,
      .wgIssue 1 ⟨0, 0, 19⟩ ⟨0, 0, 104⟩,
      .wgWait 1 ⟨0, 0, 19⟩ ⟨0, 0, 105⟩,
      .contrib 1163160 1 ⟨0, 0, 3⟩ ⟨0, 0, 106⟩,
      .waitParity 1162960 0 ⟨0, 0, 3⟩ ⟨0, 0, 108⟩,
      .wgIssue 1 ⟨0, 0, 20⟩ ⟨0, 0, 109⟩,
      .wgWait 1 ⟨0, 0, 20⟩ ⟨0, 0, 110⟩,
      .contrib 1163200 1 ⟨0, 0, 3⟩ ⟨0, 0, 111⟩,
      .waitParity 1163000 0 ⟨0, 0, 3⟩ ⟨0, 0, 113⟩,
      .wgIssue 1 ⟨0, 0, 21⟩ ⟨0, 0, 114⟩,
      .wgWait 1 ⟨0, 0, 21⟩ ⟨0, 0, 115⟩,
      .contrib 1163240 1 ⟨0, 0, 3⟩ ⟨0, 0, 116⟩,
      .waitParity 1163040 0 ⟨0, 0, 3⟩ ⟨0, 0, 118⟩,
      .wgIssue 1 ⟨0, 0, 22⟩ ⟨0, 0, 119⟩,
      .wgWait 1 ⟨0, 0, 22⟩ ⟨0, 0, 120⟩,
      .contrib 1163280 1 ⟨0, 0, 3⟩ ⟨0, 0, 121⟩,
      .waitParity 1163080 0 ⟨0, 0, 3⟩ ⟨0, 0, 123⟩,
      .wgIssue 1 ⟨0, 0, 23⟩ ⟨0, 0, 124⟩,
      .wgWait 1 ⟨0, 0, 23⟩ ⟨0, 0, 125⟩,
      .contrib 1163320 1 ⟨0, 0, 3⟩ ⟨0, 0, 126⟩,
      .waitParity 1162880 0 ⟨0, 0, 4⟩ ⟨0, 0, 128⟩,
      .wgIssue 1 ⟨0, 0, 24⟩ ⟨0, 0, 129⟩,
      .wgWait 1 ⟨0, 0, 24⟩ ⟨0, 0, 130⟩,
      .contrib 1163120 1 ⟨0, 0, 4⟩ ⟨0, 0, 131⟩,
      .waitParity 1162920 0 ⟨0, 0, 4⟩ ⟨0, 0, 133⟩,
      .wgIssue 1 ⟨0, 0, 25⟩ ⟨0, 0, 134⟩,
      .wgWait 1 ⟨0, 0, 25⟩ ⟨0, 0, 135⟩,
      .contrib 1163160 1 ⟨0, 0, 4⟩ ⟨0, 0, 136⟩,
      .waitParity 1162960 0 ⟨0, 0, 4⟩ ⟨0, 0, 138⟩,
      .wgIssue 1 ⟨0, 0, 26⟩ ⟨0, 0, 139⟩,
      .wgWait 1 ⟨0, 0, 26⟩ ⟨0, 0, 140⟩,
      .contrib 1163200 1 ⟨0, 0, 4⟩ ⟨0, 0, 141⟩,
      .waitParity 1163000 0 ⟨0, 0, 4⟩ ⟨0, 0, 143⟩,
      .wgIssue 1 ⟨0, 0, 27⟩ ⟨0, 0, 144⟩,
      .wgWait 1 ⟨0, 0, 27⟩ ⟨0, 0, 145⟩,
      .contrib 1163240 1 ⟨0, 0, 4⟩ ⟨0, 0, 146⟩,
      .waitParity 1163040 0 ⟨0, 0, 4⟩ ⟨0, 0, 148⟩,
      .wgIssue 1 ⟨0, 0, 28⟩ ⟨0, 0, 149⟩,
      .wgWait 1 ⟨0, 0, 28⟩ ⟨0, 0, 150⟩,
      .contrib 1163280 1 ⟨0, 0, 4⟩ ⟨0, 0, 151⟩,
      .waitParity 1163080 0 ⟨0, 0, 4⟩ ⟨0, 0, 153⟩,
      .wgIssue 1 ⟨0, 0, 29⟩ ⟨0, 0, 154⟩,
      .wgWait 1 ⟨0, 0, 29⟩ ⟨0, 0, 155⟩,
      .contrib 1163320 1 ⟨0, 0, 4⟩ ⟨0, 0, 156⟩,
      .waitParity 1162880 0 ⟨0, 0, 5⟩ ⟨0, 0, 158⟩,
      .wgIssue 1 ⟨0, 0, 30⟩ ⟨0, 0, 159⟩,
      .wgWait 1 ⟨0, 0, 30⟩ ⟨0, 0, 160⟩,
      .contrib 1163120 1 ⟨0, 0, 5⟩ ⟨0, 0, 161⟩,
      .waitParity 1162920 0 ⟨0, 0, 5⟩ ⟨0, 0, 163⟩,
      .wgIssue 1 ⟨0, 0, 31⟩ ⟨0, 0, 164⟩,
      .wgWait 1 ⟨0, 0, 31⟩ ⟨0, 0, 165⟩,
      .contrib 1163160 1 ⟨0, 0, 5⟩ ⟨0, 0, 166⟩,
      .contrib 46 1 ⟨0, 0, 0⟩ ⟨0, 0, 167⟩,
      .waitRound 46 ⟨0, 0, 0⟩ ⟨0, 0, 168⟩,
      .contrib 46 1 ⟨0, 0, 1⟩ ⟨0, 0, 169⟩,
      .waitRound 46 ⟨0, 0, 1⟩ ⟨0, 0, 170⟩
    ] },
  { threads := [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255],
    pre := [
      .contrib 1 1 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩,
      .waitRound 1 ⟨0, 0, 0⟩ ⟨0, 0, 1⟩
    ],
    loop? := none,
    post := [
      .contrib 41 1 ⟨0, 0, 0⟩ ⟨0, 0, 2⟩,
      .waitRound 41 ⟨0, 0, 0⟩ ⟨0, 0, 3⟩,
      .waitParity 1162880 0 ⟨0, 0, 0⟩ ⟨0, 0, 8⟩,
      .wgIssue 1 ⟨0, 0, 0⟩ ⟨0, 0, 9⟩,
      .wgWait 1 ⟨0, 0, 0⟩ ⟨0, 0, 10⟩,
      .waitParity 1162920 0 ⟨0, 0, 0⟩ ⟨0, 0, 13⟩,
      .wgIssue 1 ⟨0, 0, 1⟩ ⟨0, 0, 14⟩,
      .wgWait 1 ⟨0, 0, 1⟩ ⟨0, 0, 15⟩,
      .waitParity 1162960 0 ⟨0, 0, 0⟩ ⟨0, 0, 18⟩,
      .wgIssue 1 ⟨0, 0, 2⟩ ⟨0, 0, 19⟩,
      .wgWait 1 ⟨0, 0, 2⟩ ⟨0, 0, 20⟩,
      .waitParity 1163000 0 ⟨0, 0, 0⟩ ⟨0, 0, 23⟩,
      .wgIssue 1 ⟨0, 0, 3⟩ ⟨0, 0, 24⟩,
      .wgWait 1 ⟨0, 0, 3⟩ ⟨0, 0, 25⟩,
      .waitParity 1163040 0 ⟨0, 0, 0⟩ ⟨0, 0, 28⟩,
      .wgIssue 1 ⟨0, 0, 4⟩ ⟨0, 0, 29⟩,
      .wgWait 1 ⟨0, 0, 4⟩ ⟨0, 0, 30⟩,
      .waitParity 1163080 0 ⟨0, 0, 0⟩ ⟨0, 0, 33⟩,
      .wgIssue 1 ⟨0, 0, 5⟩ ⟨0, 0, 34⟩,
      .wgWait 1 ⟨0, 0, 5⟩ ⟨0, 0, 35⟩,
      .waitParity 1162880 0 ⟨0, 0, 1⟩ ⟨0, 0, 38⟩,
      .wgIssue 1 ⟨0, 0, 6⟩ ⟨0, 0, 39⟩,
      .wgWait 1 ⟨0, 0, 6⟩ ⟨0, 0, 40⟩,
      .waitParity 1162920 0 ⟨0, 0, 1⟩ ⟨0, 0, 43⟩,
      .wgIssue 1 ⟨0, 0, 7⟩ ⟨0, 0, 44⟩,
      .wgWait 1 ⟨0, 0, 7⟩ ⟨0, 0, 45⟩,
      .waitParity 1162960 0 ⟨0, 0, 1⟩ ⟨0, 0, 48⟩,
      .wgIssue 1 ⟨0, 0, 8⟩ ⟨0, 0, 49⟩,
      .wgWait 1 ⟨0, 0, 8⟩ ⟨0, 0, 50⟩,
      .waitParity 1163000 0 ⟨0, 0, 1⟩ ⟨0, 0, 53⟩,
      .wgIssue 1 ⟨0, 0, 9⟩ ⟨0, 0, 54⟩,
      .wgWait 1 ⟨0, 0, 9⟩ ⟨0, 0, 55⟩,
      .waitParity 1163040 0 ⟨0, 0, 1⟩ ⟨0, 0, 58⟩,
      .wgIssue 1 ⟨0, 0, 10⟩ ⟨0, 0, 59⟩,
      .wgWait 1 ⟨0, 0, 10⟩ ⟨0, 0, 60⟩,
      .waitParity 1163080 0 ⟨0, 0, 1⟩ ⟨0, 0, 63⟩,
      .wgIssue 1 ⟨0, 0, 11⟩ ⟨0, 0, 64⟩,
      .wgWait 1 ⟨0, 0, 11⟩ ⟨0, 0, 65⟩,
      .waitParity 1162880 0 ⟨0, 0, 2⟩ ⟨0, 0, 68⟩,
      .wgIssue 1 ⟨0, 0, 12⟩ ⟨0, 0, 69⟩,
      .wgWait 1 ⟨0, 0, 12⟩ ⟨0, 0, 70⟩,
      .waitParity 1162920 0 ⟨0, 0, 2⟩ ⟨0, 0, 73⟩,
      .wgIssue 1 ⟨0, 0, 13⟩ ⟨0, 0, 74⟩,
      .wgWait 1 ⟨0, 0, 13⟩ ⟨0, 0, 75⟩,
      .waitParity 1162960 0 ⟨0, 0, 2⟩ ⟨0, 0, 78⟩,
      .wgIssue 1 ⟨0, 0, 14⟩ ⟨0, 0, 79⟩,
      .wgWait 1 ⟨0, 0, 14⟩ ⟨0, 0, 80⟩,
      .waitParity 1163000 0 ⟨0, 0, 2⟩ ⟨0, 0, 83⟩,
      .wgIssue 1 ⟨0, 0, 15⟩ ⟨0, 0, 84⟩,
      .wgWait 1 ⟨0, 0, 15⟩ ⟨0, 0, 85⟩,
      .waitParity 1163040 0 ⟨0, 0, 2⟩ ⟨0, 0, 88⟩,
      .wgIssue 1 ⟨0, 0, 16⟩ ⟨0, 0, 89⟩,
      .wgWait 1 ⟨0, 0, 16⟩ ⟨0, 0, 90⟩,
      .waitParity 1163080 0 ⟨0, 0, 2⟩ ⟨0, 0, 93⟩,
      .wgIssue 1 ⟨0, 0, 17⟩ ⟨0, 0, 94⟩,
      .wgWait 1 ⟨0, 0, 17⟩ ⟨0, 0, 95⟩,
      .waitParity 1162880 0 ⟨0, 0, 3⟩ ⟨0, 0, 98⟩,
      .wgIssue 1 ⟨0, 0, 18⟩ ⟨0, 0, 99⟩,
      .wgWait 1 ⟨0, 0, 18⟩ ⟨0, 0, 100⟩,
      .waitParity 1162920 0 ⟨0, 0, 3⟩ ⟨0, 0, 103⟩,
      .wgIssue 1 ⟨0, 0, 19⟩ ⟨0, 0, 104⟩,
      .wgWait 1 ⟨0, 0, 19⟩ ⟨0, 0, 105⟩,
      .waitParity 1162960 0 ⟨0, 0, 3⟩ ⟨0, 0, 108⟩,
      .wgIssue 1 ⟨0, 0, 20⟩ ⟨0, 0, 109⟩,
      .wgWait 1 ⟨0, 0, 20⟩ ⟨0, 0, 110⟩,
      .waitParity 1163000 0 ⟨0, 0, 3⟩ ⟨0, 0, 113⟩,
      .wgIssue 1 ⟨0, 0, 21⟩ ⟨0, 0, 114⟩,
      .wgWait 1 ⟨0, 0, 21⟩ ⟨0, 0, 115⟩,
      .waitParity 1163040 0 ⟨0, 0, 3⟩ ⟨0, 0, 118⟩,
      .wgIssue 1 ⟨0, 0, 22⟩ ⟨0, 0, 119⟩,
      .wgWait 1 ⟨0, 0, 22⟩ ⟨0, 0, 120⟩,
      .waitParity 1163080 0 ⟨0, 0, 3⟩ ⟨0, 0, 123⟩,
      .wgIssue 1 ⟨0, 0, 23⟩ ⟨0, 0, 124⟩,
      .wgWait 1 ⟨0, 0, 23⟩ ⟨0, 0, 125⟩,
      .waitParity 1162880 0 ⟨0, 0, 4⟩ ⟨0, 0, 128⟩,
      .wgIssue 1 ⟨0, 0, 24⟩ ⟨0, 0, 129⟩,
      .wgWait 1 ⟨0, 0, 24⟩ ⟨0, 0, 130⟩,
      .waitParity 1162920 0 ⟨0, 0, 4⟩ ⟨0, 0, 133⟩,
      .wgIssue 1 ⟨0, 0, 25⟩ ⟨0, 0, 134⟩,
      .wgWait 1 ⟨0, 0, 25⟩ ⟨0, 0, 135⟩,
      .waitParity 1162960 0 ⟨0, 0, 4⟩ ⟨0, 0, 138⟩,
      .wgIssue 1 ⟨0, 0, 26⟩ ⟨0, 0, 139⟩,
      .wgWait 1 ⟨0, 0, 26⟩ ⟨0, 0, 140⟩,
      .waitParity 1163000 0 ⟨0, 0, 4⟩ ⟨0, 0, 143⟩,
      .wgIssue 1 ⟨0, 0, 27⟩ ⟨0, 0, 144⟩,
      .wgWait 1 ⟨0, 0, 27⟩ ⟨0, 0, 145⟩,
      .waitParity 1163040 0 ⟨0, 0, 4⟩ ⟨0, 0, 148⟩,
      .wgIssue 1 ⟨0, 0, 28⟩ ⟨0, 0, 149⟩,
      .wgWait 1 ⟨0, 0, 28⟩ ⟨0, 0, 150⟩,
      .waitParity 1163080 0 ⟨0, 0, 4⟩ ⟨0, 0, 153⟩,
      .wgIssue 1 ⟨0, 0, 29⟩ ⟨0, 0, 154⟩,
      .wgWait 1 ⟨0, 0, 29⟩ ⟨0, 0, 155⟩,
      .waitParity 1162880 0 ⟨0, 0, 5⟩ ⟨0, 0, 158⟩,
      .wgIssue 1 ⟨0, 0, 30⟩ ⟨0, 0, 159⟩,
      .wgWait 1 ⟨0, 0, 30⟩ ⟨0, 0, 160⟩,
      .waitParity 1162920 0 ⟨0, 0, 5⟩ ⟨0, 0, 163⟩,
      .wgIssue 1 ⟨0, 0, 31⟩ ⟨0, 0, 164⟩,
      .wgWait 1 ⟨0, 0, 31⟩ ⟨0, 0, 165⟩,
      .contrib 46 1 ⟨0, 0, 0⟩ ⟨0, 0, 166⟩,
      .waitRound 46 ⟨0, 0, 0⟩ ⟨0, 0, 168⟩,
      .contrib 46 1 ⟨0, 0, 1⟩ ⟨0, 0, 169⟩,
      .waitRound 46 ⟨0, 0, 1⟩ ⟨0, 0, 170⟩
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
      .waitParity 1163120 0 ⟨0, 0, (-1)⟩ ⟨0, 0, 2⟩,
      .tmaCopy 1162880 264241152 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 3⟩,
      .tmaCopy 1162880 272629760 0 512 ⟨0, 0, 0⟩ ⟨0, 0, 4⟩,
      .tmaCopy 1162880 276824064 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 5⟩,
      .contrib 1162880 1 ⟨0, 0, 0⟩ ⟨0, 0, 6⟩,
      .waitParity 1163160 0 ⟨0, 0, (-1)⟩ ⟨0, 0, 7⟩,
      .tmaCopy 1162920 319160320 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 8⟩,
      .tmaCopy 1162920 329646080 0 512 ⟨0, 0, 0⟩ ⟨0, 0, 9⟩,
      .tmaCopy 1162920 333840384 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 10⟩,
      .contrib 1162920 1 ⟨0, 0, 0⟩ ⟨0, 0, 11⟩,
      .waitParity 1163200 0 ⟨0, 0, (-1)⟩ ⟨0, 0, 12⟩,
      .tmaCopy 1162960 373358592 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 13⟩,
      .tmaCopy 1162960 383844352 0 512 ⟨0, 0, 0⟩ ⟨0, 0, 14⟩,
      .tmaCopy 1162960 388038656 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 15⟩,
      .contrib 1162960 1 ⟨0, 0, 0⟩ ⟨0, 0, 16⟩,
      .waitParity 1163240 0 ⟨0, 0, (-1)⟩ ⟨0, 0, 17⟩,
      .tmaCopy 1163000 428277760 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 18⟩,
      .tmaCopy 1163000 438763520 0 512 ⟨0, 0, 0⟩ ⟨0, 0, 19⟩,
      .tmaCopy 1163000 442957824 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 20⟩,
      .contrib 1163000 1 ⟨0, 0, 0⟩ ⟨0, 0, 21⟩,
      .waitParity 1163280 0 ⟨0, 0, (-1)⟩ ⟨0, 0, 22⟩,
      .tmaCopy 1163040 482476032 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 23⟩,
      .tmaCopy 1163040 492961792 0 512 ⟨0, 0, 0⟩ ⟨0, 0, 24⟩,
      .tmaCopy 1163040 497156096 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 25⟩,
      .contrib 1163040 1 ⟨0, 0, 0⟩ ⟨0, 0, 26⟩,
      .waitParity 1163320 0 ⟨0, 0, (-1)⟩ ⟨0, 0, 27⟩,
      .tmaCopy 1163080 537395200 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 28⟩,
      .tmaCopy 1163080 547880960 0 512 ⟨0, 0, 0⟩ ⟨0, 0, 29⟩,
      .tmaCopy 1163080 552075264 0 16384 ⟨0, 0, 0⟩ ⟨0, 0, 30⟩,
      .contrib 1163080 1 ⟨0, 0, 0⟩ ⟨0, 0, 31⟩,
      .waitParity 1163120 0 ⟨0, 0, 0⟩ ⟨0, 0, 32⟩,
      .tmaCopy 1162880 591396864 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 33⟩,
      .tmaCopy 1162880 601882624 0 512 ⟨0, 0, 1⟩ ⟨0, 0, 34⟩,
      .tmaCopy 1162880 606076928 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 35⟩,
      .contrib 1162880 1 ⟨0, 0, 1⟩ ⟨0, 0, 36⟩,
      .waitParity 1163160 0 ⟨0, 0, 0⟩ ⟨0, 0, 37⟩,
      .tmaCopy 1162920 644218880 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 38⟩,
      .tmaCopy 1162920 654704640 0 512 ⟨0, 0, 1⟩ ⟨0, 0, 39⟩,
      .tmaCopy 1162920 658898944 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 40⟩,
      .contrib 1162920 1 ⟨0, 0, 1⟩ ⟨0, 0, 41⟩,
      .waitParity 1163200 0 ⟨0, 0, 0⟩ ⟨0, 0, 42⟩,
      .tmaCopy 1162960 264307712 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 43⟩,
      .tmaCopy 1162960 272696320 0 512 ⟨0, 0, 1⟩ ⟨0, 0, 44⟩,
      .tmaCopy 1162960 276890624 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 45⟩,
      .contrib 1162960 1 ⟨0, 0, 1⟩ ⟨0, 0, 46⟩,
      .waitParity 1163240 0 ⟨0, 0, 0⟩ ⟨0, 0, 47⟩,
      .tmaCopy 1163000 319226880 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 48⟩,
      .tmaCopy 1163000 329712640 0 512 ⟨0, 0, 1⟩ ⟨0, 0, 49⟩,
      .tmaCopy 1163000 333906944 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 50⟩,
      .contrib 1163000 1 ⟨0, 0, 1⟩ ⟨0, 0, 51⟩,
      .waitParity 1163280 0 ⟨0, 0, 0⟩ ⟨0, 0, 52⟩,
      .tmaCopy 1163040 373425152 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 53⟩,
      .tmaCopy 1163040 383910912 0 512 ⟨0, 0, 1⟩ ⟨0, 0, 54⟩,
      .tmaCopy 1163040 388105216 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 55⟩,
      .contrib 1163040 1 ⟨0, 0, 1⟩ ⟨0, 0, 56⟩,
      .waitParity 1163320 0 ⟨0, 0, 0⟩ ⟨0, 0, 57⟩,
      .tmaCopy 1163080 428344320 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 58⟩,
      .tmaCopy 1163080 438830080 0 512 ⟨0, 0, 1⟩ ⟨0, 0, 59⟩,
      .tmaCopy 1163080 443024384 0 16384 ⟨0, 0, 1⟩ ⟨0, 0, 60⟩,
      .contrib 1163080 1 ⟨0, 0, 1⟩ ⟨0, 0, 61⟩,
      .waitParity 1163120 0 ⟨0, 0, 1⟩ ⟨0, 0, 62⟩,
      .tmaCopy 1162880 482345984 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 63⟩,
      .tmaCopy 1162880 492831744 0 512 ⟨0, 0, 2⟩ ⟨0, 0, 64⟩,
      .tmaCopy 1162880 497026048 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 65⟩,
      .contrib 1162880 1 ⟨0, 0, 2⟩ ⟨0, 0, 66⟩,
      .waitParity 1163160 0 ⟨0, 0, 1⟩ ⟨0, 0, 67⟩,
      .tmaCopy 1162920 537265152 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 68⟩,
      .tmaCopy 1162920 547750912 0 512 ⟨0, 0, 2⟩ ⟨0, 0, 69⟩,
      .tmaCopy 1162920 551945216 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 70⟩,
      .contrib 1162920 1 ⟨0, 0, 2⟩ ⟨0, 0, 71⟩,
      .waitParity 1163200 0 ⟨0, 0, 1⟩ ⟨0, 0, 72⟩,
      .tmaCopy 1162960 591463424 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 73⟩,
      .tmaCopy 1162960 601949184 0 512 ⟨0, 0, 2⟩ ⟨0, 0, 74⟩,
      .tmaCopy 1162960 606143488 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 75⟩,
      .contrib 1162960 1 ⟨0, 0, 2⟩ ⟨0, 0, 76⟩,
      .waitParity 1163240 0 ⟨0, 0, 1⟩ ⟨0, 0, 77⟩,
      .tmaCopy 1163000 644285440 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 78⟩,
      .tmaCopy 1163000 654771200 0 512 ⟨0, 0, 2⟩ ⟨0, 0, 79⟩,
      .tmaCopy 1163000 658965504 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 80⟩,
      .contrib 1163000 1 ⟨0, 0, 2⟩ ⟨0, 0, 81⟩,
      .waitParity 1163280 0 ⟨0, 0, 1⟩ ⟨0, 0, 82⟩,
      .tmaCopy 1163040 264374272 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 83⟩,
      .tmaCopy 1163040 272762880 0 512 ⟨0, 0, 2⟩ ⟨0, 0, 84⟩,
      .tmaCopy 1163040 276957184 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 85⟩,
      .contrib 1163040 1 ⟨0, 0, 2⟩ ⟨0, 0, 86⟩,
      .waitParity 1163320 0 ⟨0, 0, 1⟩ ⟨0, 0, 87⟩,
      .tmaCopy 1163080 319293440 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 88⟩,
      .tmaCopy 1163080 329779200 0 512 ⟨0, 0, 2⟩ ⟨0, 0, 89⟩,
      .tmaCopy 1163080 333973504 0 16384 ⟨0, 0, 2⟩ ⟨0, 0, 90⟩,
      .contrib 1163080 1 ⟨0, 0, 2⟩ ⟨0, 0, 91⟩,
      .waitParity 1163120 0 ⟨0, 0, 2⟩ ⟨0, 0, 92⟩,
      .tmaCopy 1162880 373295104 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 93⟩,
      .tmaCopy 1162880 383780864 0 512 ⟨0, 0, 3⟩ ⟨0, 0, 94⟩,
      .tmaCopy 1162880 387975168 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 95⟩,
      .contrib 1162880 1 ⟨0, 0, 3⟩ ⟨0, 0, 96⟩,
      .waitParity 1163160 0 ⟨0, 0, 2⟩ ⟨0, 0, 97⟩,
      .tmaCopy 1162920 428214272 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 98⟩,
      .tmaCopy 1162920 438700032 0 512 ⟨0, 0, 3⟩ ⟨0, 0, 99⟩,
      .tmaCopy 1162920 442894336 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 100⟩,
      .contrib 1162920 1 ⟨0, 0, 3⟩ ⟨0, 0, 101⟩,
      .waitParity 1163200 0 ⟨0, 0, 2⟩ ⟨0, 0, 102⟩,
      .tmaCopy 1162960 482412544 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 103⟩,
      .tmaCopy 1162960 492898304 0 512 ⟨0, 0, 3⟩ ⟨0, 0, 104⟩,
      .tmaCopy 1162960 497092608 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 105⟩,
      .contrib 1162960 1 ⟨0, 0, 3⟩ ⟨0, 0, 106⟩,
      .waitParity 1163240 0 ⟨0, 0, 2⟩ ⟨0, 0, 107⟩,
      .tmaCopy 1163000 537331712 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 108⟩,
      .tmaCopy 1163000 547817472 0 512 ⟨0, 0, 3⟩ ⟨0, 0, 109⟩,
      .tmaCopy 1163000 552011776 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 110⟩,
      .contrib 1163000 1 ⟨0, 0, 3⟩ ⟨0, 0, 111⟩,
      .waitParity 1163280 0 ⟨0, 0, 2⟩ ⟨0, 0, 112⟩,
      .tmaCopy 1163040 591529984 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 113⟩,
      .tmaCopy 1163040 602015744 0 512 ⟨0, 0, 3⟩ ⟨0, 0, 114⟩,
      .tmaCopy 1163040 606210048 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 115⟩,
      .contrib 1163040 1 ⟨0, 0, 3⟩ ⟨0, 0, 116⟩,
      .waitParity 1163320 0 ⟨0, 0, 2⟩ ⟨0, 0, 117⟩,
      .tmaCopy 1163080 644352000 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 118⟩,
      .tmaCopy 1163080 654837760 0 512 ⟨0, 0, 3⟩ ⟨0, 0, 119⟩,
      .tmaCopy 1163080 659032064 0 16384 ⟨0, 0, 3⟩ ⟨0, 0, 120⟩,
      .contrib 1163080 1 ⟨0, 0, 3⟩ ⟨0, 0, 121⟩,
      .waitParity 1163120 0 ⟨0, 0, 3⟩ ⟨0, 0, 122⟩,
      .tmaCopy 1162880 264244224 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 123⟩,
      .tmaCopy 1162880 272632832 0 512 ⟨0, 0, 4⟩ ⟨0, 0, 124⟩,
      .tmaCopy 1162880 276827136 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 125⟩,
      .contrib 1162880 1 ⟨0, 0, 4⟩ ⟨0, 0, 126⟩,
      .waitParity 1163160 0 ⟨0, 0, 3⟩ ⟨0, 0, 127⟩,
      .tmaCopy 1162920 319163392 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 128⟩,
      .tmaCopy 1162920 329649152 0 512 ⟨0, 0, 4⟩ ⟨0, 0, 129⟩,
      .tmaCopy 1162920 333843456 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 130⟩,
      .contrib 1162920 1 ⟨0, 0, 4⟩ ⟨0, 0, 131⟩,
      .waitParity 1163200 0 ⟨0, 0, 3⟩ ⟨0, 0, 132⟩,
      .tmaCopy 1162960 373361664 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 133⟩,
      .tmaCopy 1162960 383847424 0 512 ⟨0, 0, 4⟩ ⟨0, 0, 134⟩,
      .tmaCopy 1162960 388041728 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 135⟩,
      .contrib 1162960 1 ⟨0, 0, 4⟩ ⟨0, 0, 136⟩,
      .waitParity 1163240 0 ⟨0, 0, 3⟩ ⟨0, 0, 137⟩,
      .tmaCopy 1163000 428280832 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 138⟩,
      .tmaCopy 1163000 438766592 0 512 ⟨0, 0, 4⟩ ⟨0, 0, 139⟩,
      .tmaCopy 1163000 442960896 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 140⟩,
      .contrib 1163000 1 ⟨0, 0, 4⟩ ⟨0, 0, 141⟩,
      .waitParity 1163280 0 ⟨0, 0, 3⟩ ⟨0, 0, 142⟩,
      .tmaCopy 1163040 482479104 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 143⟩,
      .tmaCopy 1163040 492964864 0 512 ⟨0, 0, 4⟩ ⟨0, 0, 144⟩,
      .tmaCopy 1163040 497159168 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 145⟩,
      .contrib 1163040 1 ⟨0, 0, 4⟩ ⟨0, 0, 146⟩,
      .waitParity 1163320 0 ⟨0, 0, 3⟩ ⟨0, 0, 147⟩,
      .tmaCopy 1163080 537398272 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 148⟩,
      .tmaCopy 1163080 547884032 0 512 ⟨0, 0, 4⟩ ⟨0, 0, 149⟩,
      .tmaCopy 1163080 552078336 0 16384 ⟨0, 0, 4⟩ ⟨0, 0, 150⟩,
      .contrib 1163080 1 ⟨0, 0, 4⟩ ⟨0, 0, 151⟩,
      .waitParity 1163120 0 ⟨0, 0, 4⟩ ⟨0, 0, 152⟩,
      .tmaCopy 1162880 591399936 0 16384 ⟨0, 0, 5⟩ ⟨0, 0, 153⟩,
      .tmaCopy 1162880 601885696 0 512 ⟨0, 0, 5⟩ ⟨0, 0, 154⟩,
      .tmaCopy 1162880 606080000 0 16384 ⟨0, 0, 5⟩ ⟨0, 0, 155⟩,
      .contrib 1162880 1 ⟨0, 0, 5⟩ ⟨0, 0, 156⟩,
      .waitParity 1163160 0 ⟨0, 0, 4⟩ ⟨0, 0, 157⟩,
      .tmaCopy 1162920 644221952 0 16384 ⟨0, 0, 5⟩ ⟨0, 0, 158⟩,
      .tmaCopy 1162920 654707712 0 512 ⟨0, 0, 5⟩ ⟨0, 0, 159⟩,
      .tmaCopy 1162920 658902016 0 16384 ⟨0, 0, 5⟩ ⟨0, 0, 160⟩,
      .contrib 1162920 1 ⟨0, 0, 5⟩ ⟨0, 0, 161⟩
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
  { objId := 1162880, need := 33281, phases := ⟨0, 0, 6⟩, rule := .pairPingPong 1163120 (-1) 0 7, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩, ⟨0, 0, 6⟩], stepM := 1 },
  { objId := 1162960, need := 33281, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1163200 (-1) 0 7, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1163040, need := 33281, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1163280 (-1) 0 7, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1163120, need := 8, phases := ⟨0, 0, 6⟩, rule := .pairPingPong 1162880 0 7 0, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩, ⟨0, 0, 6⟩], stepM := 1 },
  { objId := 1163200, need := 8, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1162960 0 7 0, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1163280, need := 8, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1163040 0 7 0, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1162920, need := 33281, phases := ⟨0, 0, 6⟩, rule := .pairPingPong 1163160 (-1) 0 7, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩, ⟨0, 0, 6⟩], stepM := 1 },
  { objId := 1163000, need := 33281, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1163240 (-1) 0 7, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1163080, need := 33281, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1163320 (-1) 0 7, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1163160, need := 8, phases := ⟨0, 0, 6⟩, rule := .pairPingPong 1162920 0 7 0, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩, ⟨0, 0, 6⟩], stepM := 1 },
  { objId := 1163240, need := 8, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1163000 0 7 0, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1163320, need := 8, phases := ⟨0, 0, 5⟩, rule := .pairPingPong 1163080 0 7 0, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 0, 4⟩, ⟨0, 0, 5⟩], stepM := 1 },
  { objId := 1, need := 384, phases := ⟨0, 0, 1⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩], stepM := 1 },
  { objId := 41, need := 256, phases := ⟨0, 0, 1⟩, rule := .singleShot, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩], stepM := 1 },
  { objId := 46, need := 256, phases := ⟨0, 0, 2⟩, rule := .selfSync, cuts := [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩], stepM := 1 }
  ]
}
private theorem chkPart_n1 : aff_n1.checkPartition = true := by decide +kernel
private theorem chkWn_n1 : aff_n1.checkWellNumbered = true := by decide +kernel
private theorem chkEn_n1 : aff_n1.checkEnough = true := by decide +kernel
private theorem chkCs_n1 : aff_n1.checkCopySlots = true := by decide +kernel
private theorem chkGp_n1 : aff_n1.checkNoCircularWaitGrpProg = true := by decide +kernel
private theorem chkSt_n1 : checkPhaseSitePairs aff_n1.staticContribSites aff_n1.staticWaitSites = true := by decide +kernel
private theorem chkWg_n1 : checkPhaseSitePairs aff_n1.wgIssueSites aff_n1.wgWaitSites = true := by decide +kernel
private theorem chkNt_n1 : aff_n1.checkNoCircularWaitTail = true := by decide +kernel
private theorem chkExSt_n1 : aff_n1.staticContribSites.all (fun (o, _, _, _, _) => aff_n1.objects.any (·.objId == o)) = true := by decide +kernel
private theorem chkExWg_n1 : aff_n1.checkWgExact = true := by decide +kernel
private theorem chkExOb_n1_0 : (match aff_n1.objects[0]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_1 : (match aff_n1.objects[1]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_2 : (match aff_n1.objects[2]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_3 : (match aff_n1.objects[3]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_4 : (match aff_n1.objects[4]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_5 : (match aff_n1.objects[5]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_6 : (match aff_n1.objects[6]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_7 : (match aff_n1.objects[7]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_8 : (match aff_n1.objects[8]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_9 : (match aff_n1.objects[9]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_10 : (match aff_n1.objects[10]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_11 : (match aff_n1.objects[11]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_12 : (match aff_n1.objects[12]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_13 : (match aff_n1.objects[13]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkExOb_n1_14 : (match aff_n1.objects[14]? with | some ob => aff_n1.checkObjExact ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_0 : (match aff_n1.objects[0]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_1 : (match aff_n1.objects[1]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_2 : (match aff_n1.objects[2]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_3 : (match aff_n1.objects[3]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_4 : (match aff_n1.objects[4]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_5 : (match aff_n1.objects[5]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_6 : (match aff_n1.objects[6]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_7 : (match aff_n1.objects[7]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_8 : (match aff_n1.objects[8]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_9 : (match aff_n1.objects[9]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_10 : (match aff_n1.objects[10]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_11 : (match aff_n1.objects[11]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_12 : (match aff_n1.objects[12]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_13 : (match aff_n1.objects[13]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
private theorem chkOrdOb_n1_14 : (match aff_n1.objects[14]? with | some ob => aff_n1.checkObjOrderRule ob | none => true) = true := by decide +kernel
theorem chkAll_n1 : aff_n1.checkAll = true :=
  AffSpec.checkAll_of_split chkPart_n1 chkWn_n1 chkEn_n1 chkCs_n1 chkGp_n1 chkSt_n1 chkWg_n1 chkNt_n1
    (list_all_of_idx (n := 15) rfl (by intro i hi; match i with | 0 => exact chkExOb_n1_0 | 1 => exact chkExOb_n1_1 | 2 => exact chkExOb_n1_2 | 3 => exact chkExOb_n1_3 | 4 => exact chkExOb_n1_4 | 5 => exact chkExOb_n1_5 | 6 => exact chkExOb_n1_6 | 7 => exact chkExOb_n1_7 | 8 => exact chkExOb_n1_8 | 9 => exact chkExOb_n1_9 | 10 => exact chkExOb_n1_10 | 11 => exact chkExOb_n1_11 | 12 => exact chkExOb_n1_12 | 13 => exact chkExOb_n1_13 | 14 => exact chkExOb_n1_14 | _ + 15 => omega))
    chkExSt_n1 chkExWg_n1
    (list_all_of_idx (n := 15) rfl (by intro i hi; match i with | 0 => exact chkOrdOb_n1_0 | 1 => exact chkOrdOb_n1_1 | 2 => exact chkOrdOb_n1_2 | 3 => exact chkOrdOb_n1_3 | 4 => exact chkOrdOb_n1_4 | 5 => exact chkOrdOb_n1_5 | 6 => exact chkOrdOb_n1_6 | 7 => exact chkOrdOb_n1_7 | 8 => exact chkOrdOb_n1_8 | 9 => exact chkOrdOb_n1_9 | 10 => exact chkOrdOb_n1_10 | 11 => exact chkOrdOb_n1_11 | 12 => exact chkOrdOb_n1_12 | 13 => exact chkOrdOb_n1_13 | 14 => exact chkOrdOb_n1_14 | _ + 15 => omega))
private theorem chkMatchHead_n1 : (!summary.dynamicCopyWg && summary.hasDynamicObjects && summary.ntid == aff_n1.ntid && dom_n1.tQ == 0 && dom_n1.tC == 1 && summary.groups.length == aff_n1.groups.length && unroll_n1.length == aff_n1.groups.length && base_n1.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2) && shTop_n1.all isCtaUniformAtom && shLoop_n1.all noIter1 && (match extendAtoms dom_n1 tmapVals_n1 none 64 base_n1 shTop_n1 with | none => false | some atomsTop => atomsTop.all (fun p => isCtaUniformAtom p.1 && isCtaUniformSymVal p.2))) = true := by decide +kernel
private theorem chkMatchAt_n1 : (extendAtoms dom_n1 tmapVals_n1 none 64 base_n1 shTop_n1).isSome = true := by decide +kernel
private theorem chkMatchG_n1_0 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 0 = true := by decide +kernel
private theorem chkMatchG_n1_1 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 1 = true := by decide +kernel
private theorem chkMatchG_n1_2 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 2 = true := by decide +kernel
private theorem chkMatchG_n1_3 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 3 = true := by decide +kernel
private theorem chkMatchG_n1_4 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 4 = true := by decide +kernel
private theorem chkMatchG_n1_5 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 5 = true := by decide +kernel
private theorem chkMatchG_n1_6 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 6 = true := by decide +kernel
private theorem chkMatchG_n1_7 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 7 = true := by decide +kernel
private theorem chkMatchG_n1_8 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 8 = true := by decide +kernel
private theorem chkMatchG_n1_9 : checkDlfMatchesGroupAt summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 9 = true := by decide +kernel
private theorem chkMatchObs_n1 : (match extendAtoms dom_n1 tmapVals_n1 none 64 base_n1 shTop_n1 with | none => false | some atomsTop => checkObjectsMatchAff dom_n1 tmapVals_n1 64 atomsTop summary.objects aff_n1.objects) = true := by decide +kernel
theorem chkMatch_n1 :
    checkDlfMatchesAffSpec summary aff_n1 dom_n1 tmapVals_n1 base_n1 shTop_n1 shLoop_n1 unroll_n1 64 = true :=
  checkDlfMatchesAffSpec_of_split chkMatchHead_n1
    (checkDlfMatchesGroups_of_idx (n := 10) (by decide +kernel) chkMatchAt_n1 (by intro i hi; match i with | 0 => exact chkMatchG_n1_0 | 1 => exact chkMatchG_n1_1 | 2 => exact chkMatchG_n1_2 | 3 => exact chkMatchG_n1_3 | 4 => exact chkMatchG_n1_4 | 5 => exact chkMatchG_n1_5 | 6 => exact chkMatchG_n1_6 | 7 => exact chkMatchG_n1_7 | 8 => exact chkMatchG_n1_8 | 9 => exact chkMatchG_n1_9 | _ + 10 => omega))
    chkMatchObs_n1

end DeepGEMM.sm90_fp8_gemm_1d2d_impl.«a66a19d11f».DLF
