import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_hdim128_bf16_sm80.sm90.flash_bwd_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-`DRF`, zero-SMT Data-Race-Freedom summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».DRF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.const 0)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 224 (Width.w64))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4))
private def t2 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t1)
private def t3 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.const 4294967295) (t2)
private def t4 : SymTerm := SymTerm.app3 (Fn3.selp) (t0) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t1) (SymTerm.const 4))) (t3))
private def t5 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6)
private def t6 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (t4) (t5))
private def t7 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t8 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.const 27))) (SymTerm.const 5)
private def t9 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t8) (SymTerm.const 31))) (SymTerm.const 2097150))) (SymTerm.const 10)
private def t10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.const 30))
private def t11 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 2)
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t10) (SymTerm.const 31)) (SymTerm.const 29))) (SymTerm.const 4294967288))
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 6)) (SymTerm.const 448)
private def t14 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.const 26))) (SymTerm.const 6)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t13) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 3)) (SymTerm.const 24))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t13) (SymTerm.const 3))
private def t16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 1073741820))) (SymTerm.const 1))) (t15)
private def t17 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t16) (SymTerm.const 1)
private def t18 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 648 (Width.w32))) (SymTerm.const 1)
private def t19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 648 (Width.w32)))) (SymTerm.const 1))) (SymTerm.const 1)
private def t20 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 288) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 289) (SymTerm.var (Var.tid)) (t19))))
private def t21 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 286) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 287) (SymTerm.var (Var.tid)) (t19))))
private def t22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t17) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 4)) (SymTerm.const 0)) (SymTerm.const 64) (SymTerm.const 4294967232))
private def t23 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 280) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 281) (SymTerm.var (Var.tid)) (t19))))
private def t24 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 278) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 279) (SymTerm.var (Var.tid)) (t19))))
private def t25 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 284) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 285) (SymTerm.var (Var.tid)) (t19))))
private def t26 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 282) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 283) (SymTerm.var (Var.tid)) (t19))))
private def t27 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 276) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 277) (SymTerm.var (Var.tid)) (t19))))
private def t28 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 274) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 275) (SymTerm.var (Var.tid)) (t19))))
private def t29 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 272) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 273) (SymTerm.var (Var.tid)) (t19))))
private def t30 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 270) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 271) (SymTerm.var (Var.tid)) (t19))))
private def t31 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 264) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 265) (SymTerm.var (Var.tid)) (t19))))
private def t32 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 262) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 263) (SymTerm.var (Var.tid)) (t19))))
private def t33 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 268) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 269) (SymTerm.var (Var.tid)) (t19))))
private def t34 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 266) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 267) (SymTerm.var (Var.tid)) (t19))))
private def t35 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 260) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 261) (SymTerm.var (Var.tid)) (t19))))
private def t36 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 258) (SymTerm.var (Var.tid)) (t19)))) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.param 384 (Width.w32))) (SymTerm.app3 (Fn3.selp) (t18) (SymTerm.const 0) (SymTerm.app2 (Fn2.carried 148 3 259) (SymTerm.var (Var.tid)) (t19))))
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t7) (SymTerm.const 29))
private def t38 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t37) (SymTerm.const 3)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t38) (SymTerm.const 6)) (SymTerm.const 448)
private def t40 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t37) (SymTerm.const 536870904))) (SymTerm.const 3)
private def t41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t39) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t40) (SymTerm.const 56))) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t39) (SymTerm.const 3))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t14) (SymTerm.const 9))
private def t42 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t41) (SymTerm.const 1)
private def t43 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t38)
private def t44 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t43)
private def t45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t4) (t5)
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t44) (t45)))
private def t47 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.var (Var.param 192 (Width.w32))))
private def t48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (t47)
private def t49 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t3) (SymTerm.const 4294967295)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 552 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY))))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 576 (Width.w64))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t3)))
private def t50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 576 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t5))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t40))) (t49)
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t50) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 600 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))))
private def t52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 480 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t51) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 576 (Width.w64))) (t43))) (SymTerm.const 1))
private def t53 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidY)))
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 64)
private def t55 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3))
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t54) (t55)
private def t57 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidZ)))
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app1 (Fn1.pnot) (t0)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 576 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t53) (SymTerm.var (Var.param 552 (Width.w64))))) (SymTerm.const (-1))
private def t59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7))) (SymTerm.const 8)
private def t60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t49) (t58)) (t59)
private def t61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 4) (t49)) (t58)) (t59)
private def t62 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t40) (SymTerm.const 64)) (SymTerm.var (Var.param 192 (Width.w32))))
private def t63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t46) (t62)
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t52) (SymTerm.const 128)
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 64) (t49)) (t58)) (t59)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 68) (t49)) (t58)) (t59)
private def t67 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t6) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t44) (SymTerm.const 32)) (t45)))
private def t68 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t67) (t47)
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 480 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t51) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t43) (SymTerm.const 32)) (SymTerm.var (Var.param 576 (Width.w64))))) (SymTerm.const 1))
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 32) (t54)) (t55)
private def t71 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t67) (t62)
private def t72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t69) (SymTerm.const 128)

def summary : DrfSummary :=
  { ntid := 256
    params := [(224, Width.w64), (180, Width.w32), (648, Width.w32), (504, Width.w64), (640, Width.w64), (96, Width.w32), (204, Width.w32), (196, Width.w32), (192, Width.w32), (480, Width.w64), (576, Width.w64), (552, Width.w64), (600, Width.w64)]
    sync := {
      ntid := 256
      params := [(224, Width.w64), (180, Width.w32), (648, Width.w32), (504, Width.w64), (640, Width.w64), (96, Width.w32), (204, Width.w32), (196, Width.w32), (192, Width.w32), (480, Width.w64), (576, Width.w64), (552, Width.w64), (600, Width.w64)]
      groups := [
      { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
        items := [
          .op 337 0 (t6) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0)
        ] }
      ]
      objects := []
      cutLines := []
      cutFacts := [] }
    sharedAccesses := [
  { id := 0
    site := 319
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := t17
    bytes := 4
    parts := 1
    values := [(Width.w32, t20)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 311 },
  { id := 1
    site := 320
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 1024)
    bytes := 4
    parts := 1
    values := [(Width.w32, t21)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 312 },
  { id := 2
    site := 323
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := t22
    bytes := 4
    parts := 1
    values := [(Width.w32, t23)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 315 },
  { id := 3
    site := 324
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 1024)
    bytes := 4
    parts := 1
    values := [(Width.w32, t24)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 316 },
  { id := 4
    site := 325
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 4096)
    bytes := 4
    parts := 1
    values := [(Width.w32, t25)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 317 },
  { id := 5
    site := 326
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 5120)
    bytes := 4
    parts := 1
    values := [(Width.w32, t26)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 318 },
  { id := 6
    site := 327
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 4096)
    bytes := 4
    parts := 1
    values := [(Width.w32, t27)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 319 },
  { id := 7
    site := 328
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 5120)
    bytes := 4
    parts := 1
    values := [(Width.w32, t28)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 320 },
  { id := 8
    site := 329
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 8192)
    bytes := 4
    parts := 1
    values := [(Width.w32, t29)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 321 },
  { id := 9
    site := 330
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 9216)
    bytes := 4
    parts := 1
    values := [(Width.w32, t30)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 322 },
  { id := 10
    site := 331
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 8192)
    bytes := 4
    parts := 1
    values := [(Width.w32, t31)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 323 },
  { id := 11
    site := 332
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 9216)
    bytes := 4
    parts := 1
    values := [(Width.w32, t32)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 324 },
  { id := 12
    site := 333
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 12288)
    bytes := 4
    parts := 1
    values := [(Width.w32, t33)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 325 },
  { id := 13
    site := 334
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t17) (SymTerm.const 13312)
    bytes := 4
    parts := 1
    values := [(Width.w32, t34)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 326 },
  { id := 14
    site := 335
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 12288)
    bytes := 4
    parts := 1
    values := [(Width.w32, t35)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 327 },
  { id := 15
    site := 336
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t22) (SymTerm.const 13312)
    bytes := 4
    parts := 1
    values := [(Width.w32, t36)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 328 },
  { id := 16
    site := 346
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t42) (SymTerm.const 4096)
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 338 },
  { id := 17
    site := 347
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t6
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t42) (SymTerm.const 12288)
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 339 },
  { id := 18
    site := 360
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t46
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t42) (SymTerm.const 8192)
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 351 },
  { id := 19
    site := 367
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := t48
    addr := t42
    bytes := 16
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 357 }
  ]
    globalWrites := [
  { site := 368
    guard := t48
    addr := t52
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t56, t57, t60] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 368
    guard := t48
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t52) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t56, t57, t61] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 371
    guard := t63
    addr := t64
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t56, t57, t65] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 371
    guard := t63
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t64) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t56, t57, t66] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 382
    guard := t68
    addr := t69
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t70, t57, t60] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 382
    guard := t68
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t69) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t70, t57, t61] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 385
    guard := t71
    addr := t72
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t70, t57, t65] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 385
    guard := t71
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t72) (SymTerm.const 8)
    bytes := 8
    span := 4
    elem := { view := 0, indices := [t53, t70, t57, t66] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».DRF
