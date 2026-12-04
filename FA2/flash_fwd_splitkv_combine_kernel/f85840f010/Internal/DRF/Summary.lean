import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm90.flash_fwd_split_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-`DRF`, zero-SMT Data-Race-Freedom summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_fwd_splitkv_combine_kernel.f85840f010.DRF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
private def t1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 30))
private def t2 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t1) (SymTerm.const 2)
private def t3 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t1) (SymTerm.const 4294967292)))
private def t4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t3)) (SymTerm.const 2))
private def t5 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 176 (Width.w32)))) (SymTerm.var (Var.param 180 (Width.w32))))
private def t6 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2))
private def t7 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t5) (t6)) (t3)
private def t8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t0) (SymTerm.const 27))
private def t9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t8) (SymTerm.const 4294967264))
private def t10 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t8) (SymTerm.const 5)
private def t11 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t10) (SymTerm.const 2)
private def t12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 20) (SymTerm.const 0)) (t11)
private def t13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 640)
private def t14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 1280)
private def t15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t12) (SymTerm.const 1920)
private def t16 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 127)
private def t17 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 192 0)) (SymTerm.var (Var.memRead 207 0))) (SymTerm.var (Var.memRead 211 0))) (SymTerm.var (Var.memRead 213 0))
private def t18 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t17) (SymTerm.var (Var.memRead 221 0))) (SymTerm.var (Var.memRead 226 0))) (SymTerm.var (Var.memRead 231 0))
private def t19 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t18) (SymTerm.var (Var.memRead 236 0))) (SymTerm.var (Var.memRead 241 0))
private def t20 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) false (FTy.f32) false) (t19) (SymTerm.const 4286578688)) (SymTerm.const 0) (t19)
private def t21 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 192 0)) (t20)) (SymTerm.const 1069066811))
private def t22 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 207 0)) (t20)) (SymTerm.const 1069066811))
private def t23 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 211 0)) (t20)) (SymTerm.const 1069066811))
private def t24 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 213 0)) (t20)) (SymTerm.const 1069066811))
private def t25 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t21) (t22)) (t23)) (t24)) (SymTerm.var (Var.memRead 262 0))
private def t26 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t25) (SymTerm.var (Var.memRead 266 0))) (SymTerm.var (Var.memRead 270 0))) (SymTerm.var (Var.memRead 274 0))
private def t27 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t26) (SymTerm.var (Var.memRead 278 0))
private def t28 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) true (FTy.f32) false) (t27) (SymTerm.const 0)) (SymTerm.const 2139095040) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.lg2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (t27)) (SymTerm.const 1060205080) (t20))
private def t29 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 192 0)) (t28)) (SymTerm.const 1069066811))
private def t30 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 207 0)) (t28)) (SymTerm.const 1069066811))
private def t31 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 211 0)) (t28)) (SymTerm.const 1069066811))
private def t32 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.var (Var.memRead 213 0)) (t28)) (SymTerm.const 1069066811))
private def t33 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 0)))
private def t34 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t10))
private def t36 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 465 (Width.w8))) (SymTerm.const 0)
private def t37 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 464 (Width.w8))) (SymTerm.const 0)
private def t38 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t36) (t37)
private def t39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.sreg (SReg.ctaidX)))) (SymTerm.const 4)
private def t40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32)
private def t41 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t40)
private def t42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t39) (t41)
private def t43 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t42) (t43)
private def t45 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 96 (Width.w32)))
private def t46 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (t36)) (t37)
private def t47 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t36) (SymTerm.app1 (Fn1.pnot) (t37))
private def t48 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t42) (t43)
private def t50 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 96 (Width.w32)))
private def t51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t50) (SymTerm.const 1)
private def t52 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t5) (t52)
private def t54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t51) (SymTerm.const 1)) (SymTerm.const 3)) (t51) (SymTerm.const 0)) (t53)) (t51)
private def t55 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t35) (t54)
private def t56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t55) (t54))
private def t57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t56) (t53)
private def t58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t57) (t51)
private def t59 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 465 (Width.w8)))) (SymTerm.const 0)
private def t60 : SymTerm := SymTerm.app3 (Fn3.selp) (t59) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 1)
private def t61 : SymTerm := SymTerm.app3 (Fn3.selp) (t59) (SymTerm.const 1) (SymTerm.var (Var.param 176 (Width.w32)))
private def t62 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t58) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t60))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t56) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t57) (t53))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t61)))
private def t63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 176 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32)))
private def t64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t62) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t57) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t58) (t51))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t63)))
private def t65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t5) (t53)
private def t66 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t65) (t50)
private def t67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 4294967295)
private def t68 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32)))
private def t69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t67) (t68)
private def t70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t66) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t69) (t68)))
private def t71 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t66) (t70)
private def t72 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t50)
private def t73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t72) (SymTerm.const 4294967295)
private def t74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t69) (SymTerm.var (Var.param 180 (Width.w32)))
private def t75 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0)
private def t76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t74) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t75) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.const 31)))
private def t77 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (t76)
private def t78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (t77)
private def t79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t71) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t78) (t77)))
private def t80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t71) (t79)) (t70)) (t79)
private def t81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t55) (t80)
private def t82 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t55) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t81) (t80))
private def t83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t82) (t70)
private def t84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t82) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t83) (t70))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t61) (SymTerm.var (Var.param 180 (Width.w32)))))
private def t85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t83) (t79)
private def t86 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t78) (t72)
private def t87 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t76) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0)
private def t88 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t86) (t60)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t87) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t76) (SymTerm.const 31))))
private def t89 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t83) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t85) (t79))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t76) (t63)))
private def t90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t65) (t66)
private def t91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32)))
private def t92 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (t91)
private def t93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t67) (t92)
private def t94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (t90) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t93) (t92)))
private def t95 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t81) (t94)
private def t96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t81) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t95) (t94))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t61) (t91)))
private def t97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t64) (t84)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t85) (t88))) (t89)) (t96)
private def t98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t93) (SymTerm.var (Var.param 180 (Width.w32)))
private def t99 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t91) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0)
private def t100 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t98) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t99) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t91) (SymTerm.const 31)))
private def t101 : SymTerm := SymTerm.app1 (Fn1.iun (IUn.abs) { basic := Basic.s, width := Width.w32 }) (t100)
private def t102 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t73) (t101)
private def t103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t90) (t94)) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t102) (t101)))
private def t104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t95) (t103)
private def t105 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t102) (t72)
private def t106 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (t100) (SymTerm.const 0)) (SymTerm.const 1) (SymTerm.const 0)
private def t107 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t105) (t60)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t106) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t100) (SymTerm.const 31))))
private def t108 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t95) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t104) (t103))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t100) (t63)))
private def t109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t97) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t104) (t107))) (t108)) (SymTerm.const 2))
private def t110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t6) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t40))
private def t111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t110) (t54)
private def t112 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t111) (t80)
private def t113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t112) (t94)
private def t114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t110) (t54)
private def t115 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t114) (t53)
private def t116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t115) (t51)
private def t117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t112) (t94)
private def t118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t117) (t103)) (t99)
private def t119 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t98)
private def t120 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t105)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t117) (t103))) (t106)
private def t121 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t111) (t80)
private def t122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t121) (t70)
private def t123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t116) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t118) (t48)) (t119))) (t120)) (t122)
private def t124 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t121) (t70)
private def t125 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t124) (t79)
private def t126 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t74)
private def t127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t124) (t79)) (t87)) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t86))
private def t128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t123) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t125) (t48)) (t126)) (t75))) (t127)
private def t129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t115) (t51)
private def t130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t128) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t48) (t129))
private def t131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t116) (t120)) (t127)
private def t132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t113) (t45)
private def t133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t116) (t132)) (t120)) (t122)) (t127)
private def t134 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 176 (Width.w32)))
private def t135 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t118) (t119)
private def t136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t125) (t126)) (t75)
private def t137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t114) (t53)
private def t138 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t132) (t135)) (t122)) (t136)) (t129)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t137) (t52))
private def t139 : SymTerm := SymTerm.app3 (Fn3.selp) (t46) (t138) (SymTerm.app3 (Fn3.selp) (t47) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t135) (t136)) (t129)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t133) (t134))) (t138))
private def t140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t137) (t52)
private def t141 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t6)
private def t142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t141) (t10)
private def t143 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t5)))
private def t144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t142) (t91)
private def t145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 128 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t144))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t9) (SymTerm.const 2)))
private def t146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t144) (t91)
private def t147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t142) (t146)) (SymTerm.var (Var.param 180 (Width.w32)))
private def t148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t145) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t147)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 136 (Width.w64))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t142) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (t147) (t146)))))
private def t149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t148) (SymTerm.const 1))
private def t150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t141) (t40)
private def t151 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (t150) (t91))
private def t152 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (t150) (t91)) (SymTerm.var (Var.param 180 (Width.w32))))
private def t153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t152) (t43)) (SymTerm.const (-1))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t43) (t151)) (t45)) (SymTerm.const (-1)))
private def t154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t153) (t39)) (t41)
private def t155 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 32))) (SymTerm.const 4)

def summary : DrfSummary :=
  { ntid := 128
    params := [(444, Width.w32), (96, Width.w32), (176, Width.w32), (180, Width.w32), (168, Width.w64), (120, Width.w64), (204, Width.w32), (464, Width.w8), (160, Width.w64), (465, Width.w8), (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64)]
    sync := {
      ntid := 128
      params := [(444, Width.w32), (96, Width.w32), (176, Width.w32), (180, Width.w32), (168, Width.w64), (120, Width.w64), (204, Width.w32), (464, Width.w8), (160, Width.w64), (465, Width.w8), (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64)]
      groups := [
      { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
        items := [
          .op 180 0 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
          .op 221 1 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 226 2 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 231 3 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 236 4 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 241 5 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 262 6 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 266 7 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 270 8 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 274 9 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 278 10 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 505 11 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.const 1)
        ] }
      ]
      objects := []
      cutLines := []
      cutFacts := [] }
    sharedAccesses := [
  { id := 0
    site := 122
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := t4
    bytes := 4
    parts := 1
    values := [(Width.w32, SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.var (Var.param 444 (Width.w32)))) (t7)) (SymTerm.const 4286578688) (SymTerm.var (Var.memRead 114 0)))]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 112 },
  { id := 1
    site := 136
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 640)
    bytes := 4
    parts := 1
    values := [(Width.w32, SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 32)) (SymTerm.var (Var.param 444 (Width.w32)))) (t7)) (SymTerm.const 4286578688) (SymTerm.var (Var.memRead 133 0)))]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 124 },
  { id := 2
    site := 150
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 1280)
    bytes := 4
    parts := 1
    values := [(Width.w32, SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 64)) (SymTerm.var (Var.param 444 (Width.w32)))) (t7)) (SymTerm.const 4286578688) (SymTerm.var (Var.memRead 147 0)))]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 136 },
  { id := 3
    site := 164
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (t4) (SymTerm.const 1920)
    bytes := 4
    parts := 1
    values := [(Width.w32, SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t2) (SymTerm.const 96)) (SymTerm.var (Var.param 444 (Width.w32)))) (t7)) (SymTerm.const 4286578688) (SymTerm.var (Var.memRead 161 0)))]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [0]
    syncOrder := 148 },
  { id := 4
    site := 192
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := t12
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 173 },
  { id := 5
    site := 207
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := t13
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 187 },
  { id := 6
    site := 211
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := t14
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 190 },
  { id := 7
    site := 213
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.const 1
    addr := t15
    bytes := 4
    parts := 1
    values := []
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [1]
    syncOrder := 191 },
  { id := 8
    site := 480
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.var (Var.param 444 (Width.w32)))))
    addr := t12
    bytes := 4
    parts := 1
    values := [(Width.w32, t29)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [11]
    syncOrder := 436 },
  { id := 9
    site := 488
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 32)) (SymTerm.var (Var.param 444 (Width.w32)))))
    addr := t13
    bytes := 4
    parts := 1
    values := [(Width.w32, t30)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [11]
    syncOrder := 443 },
  { id := 10
    site := 496
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 64)) (SymTerm.var (Var.param 444 (Width.w32)))))
    addr := t14
    bytes := 4
    parts := 1
    values := [(Width.w32, t31)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [11]
    syncOrder := 450 },
  { id := 11
    site := 504
    group := 0
    write := true
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t16) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t9) (SymTerm.const 96)) (SymTerm.var (Var.param 444 (Width.w32)))))
    addr := t15
    bytes := 4
    parts := 1
    values := [(Width.w32, t32)]
    iters := []
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [11]
    syncOrder := 457 },
  { id := 12
    site := 549
    group := 0
    write := false
    async := false
    engine := false
    atomic := false
    morallyStrong := false
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 1))
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t11) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 20))
    bytes := 4
    parts := 1
    values := []
    iters := [(0, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 1))) (SymTerm.const 1))]
    epoch := { startTopEpoch := 0, doneTopEpoch := 0, topOrder := 0, loopChain := [], beforeLoops := [], afterLoops := [] }
    syncPath := [12]
    syncOrder := 500 }
  ]
    globalWrites := [
  { site := 317
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t33) (t34)
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 160 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t35) (SymTerm.const 2))
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.app3 (Fn3.selp) (t38) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t44) (t45)) (SymTerm.app3 (Fn3.selp) (t46) (t42) (SymTerm.app3 (Fn3.selp) (t47) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t44) (t48)) (t42))), SymTerm.app3 (Fn3.selp) (t38) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t44) (t45)) (SymTerm.app3 (Fn3.selp) (t46) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t47) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t44) (t48)) (SymTerm.const 0))), SymTerm.app3 (Fn3.selp) (t38) (t49) (SymTerm.app3 (Fn3.selp) (t46) (SymTerm.const 0) (SymTerm.app3 (Fn3.selp) (t47) (t49) (SymTerm.const 0)))] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 473
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t33) (SymTerm.app1 (Fn1.pnot) (t34))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (t35) (t5)))
    addr := t109
    bytes := 4
    span := 1
    elem := { view := 1, indices := [SymTerm.app3 (Fn3.selp) (t38) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t113) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (t130) (t50))) (SymTerm.app3 (Fn3.selp) (t46) (t131) (SymTerm.app3 (Fn3.selp) (t47) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t133) (t134)) (t131))), SymTerm.app3 (Fn3.selp) (t38) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.s, width := Width.w64 }) (t130) (t50)) (t139), SymTerm.app3 (Fn3.selp) (t38) (t137) (SymTerm.app3 (Fn3.selp) (t46) (t140) (SymTerm.app3 (Fn3.selp) (t47) (t137) (t140)))] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 593
    guard := t143
    addr := t149
    bytes := 4
    span := 2
    elem := { view := 0, indices := [t151, t154, t152, t155] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] },
  { site := 593
    guard := t143
    addr := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t149) (SymTerm.const 4)
    bytes := 4
    span := 2
    elem := { view := 0, indices := [t151, t154, t152, SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 2) (t155)] }
    loop := none
    atomic := false
    writerCta := []
    writerThread := SymTerm.unknown
    writerInst := []
    writerDomain := [] }
  ]
    cutLines := []
    cutFacts := [] }

end FA_2.flash_fwd_splitkv_combine_kernel.f85840f010.DRF
