import Reconstruct.Numerics.Core

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `flash_fwd_splitkv_combine_kernel` (sm100, `sm100_fe97c4e96a`).
- Lowered module: `Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm100.flash_fwd_split_hdim128_bf16_sm80`
- PTX: `compiled/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_split_hdim128_bf16_sm80/sm100/flash_fwd_split_hdim128_bf16_sm80.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_fe97c4e96a.Numerics

def t_0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
def t_1 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 176 (Width.w32))))
def t_2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2))
def t_3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t_1) (t_2)
def t_4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3))
def t_5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_2) (t_4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_1) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t_0)))) (SymTerm.const 2))
def t_6 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 4286578688) (SymTerm.app2 (Fn2.readOf 0 151 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))
def t_7 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
def t_8 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_7) (SymTerm.const 5)
def t_9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)) (SymTerm.const 31))
def t_10 : SymTerm := substTid (t_9) (t_6)
def t_11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 31))
def t_12 : SymTerm := substTid (t_11) (t_6)
def t_13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_11) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_11) (SymTerm.const 4)) (SymTerm.const 31))
def t_14 : SymTerm := substTid (t_13) (t_6)
def t_15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)) (SymTerm.const 31))
def t_16 : SymTerm := substTid (t_15) (t_6)
def t_17 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_15) (SymTerm.const 5)) (SymTerm.const 5)
def t_18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_17) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_15) (SymTerm.const 4)) (SymTerm.const 31))
def t_19 : SymTerm := substTid (t_18) (t_6)
def t_20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_17) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_15) (SymTerm.const 2)) (SymTerm.const 31))
def t_21 : SymTerm := substTid (t_20) (t_6)
def t_22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_20) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_20) (SymTerm.const 4)) (SymTerm.const 31))
def t_23 : SymTerm := substTid (t_22) (t_6)
def t_24 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_6) (t_10)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_12) (t_14))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_16) (t_19)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_21) (t_23)))
def t_25 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) false (FTy.f32) false) (t_24) (SymTerm.const 4286578688)) (SymTerm.const 0) (t_24)
def t_26 : SymTerm := substTid (t_9) (t_25)
def t_27 : SymTerm := substTid (t_11) (t_25)
def t_28 : SymTerm := substTid (t_13) (t_25)
def t_29 : SymTerm := substTid (t_15) (t_25)
def t_30 : SymTerm := substTid (t_18) (t_25)
def t_31 : SymTerm := substTid (t_20) (t_25)
def t_32 : SymTerm := substTid (t_22) (t_25)
def t_33 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_6) (t_25)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_10) (t_26)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_12) (t_27)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_14) (t_28)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_16) (t_29)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_19) (t_30)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_21) (t_31)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_23) (t_32)) (SymTerm.const 1069066811)))))
def t_34 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) true (FTy.f32) false) (t_33) (SymTerm.const 0)) (SymTerm.const 2139095040) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.lg2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (t_33)) (SymTerm.const 1060205080) (t_25))
def t_35 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_6) (t_34)) (SymTerm.const 1069066811))
def t_36 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
def t_37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 7)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_36) (SymTerm.const 2))
def t_38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_37) (SymTerm.const 0)
def t_39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_38) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_38) (SymTerm.const 20)) (SymTerm.const 2))
def t_40 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_39) (SymTerm.const 2)
def t_41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_39) (SymTerm.const 31))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_39) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_40) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_39) (SymTerm.const 2)) (SymTerm.const 12))) (t_37))
def t_42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_41) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_39) (SymTerm.var (Var.tid))) (t_41))
def t_43 : SymTerm := SymTerm.app2 (Fn2.readOf 0 133 0) (t_39) (SymTerm.var (Var.iter 0))
def t_44 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_39) (SymTerm.const 3)))) (SymTerm.const 4286578688) (t_43)
def t_45 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_40) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (t_44)
def t_46 : SymTerm := SymTerm.app3 (Fn3.selp) (t_42) (t_45) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_37))
def t_47 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 4)
def t_48 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 2147483644))) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 1)
def t_49 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_7) (SymTerm.const 2)
def t_50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 0) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_47) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t_48) (SymTerm.const 4))) (SymTerm.const 20) (t_49))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 20))
def t_51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_50) (SymTerm.const 0)
def t_52 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_51) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.const 2)
def t_53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_51) (SymTerm.const 20)
def t_54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_52) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_53) (SymTerm.const 2))
def t_55 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_54) (SymTerm.const 31))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_54) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_54) (SymTerm.const 2)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_54) (SymTerm.const 2)) (SymTerm.const 12))) (t_50))
def t_56 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_54) (SymTerm.var (Var.tid))) (t_55)
def t_57 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_55) (t_56)
def t_58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_52) (SymTerm.const 1)) (t_53)
def t_59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_58) (SymTerm.const 7)
def t_60 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_58) (SymTerm.const 31)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_59) (SymTerm.var (Var.param 444 (Width.w32)))))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_58) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_59) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_58) (SymTerm.const 1)) (SymTerm.const 508))) (t_50))
def t_61 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_58) (SymTerm.var (Var.tid))) (t_60)
def t_62 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_60) (t_61)
def t_63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_57) (SymTerm.app1 (Fn1.pnot) (t_62))
def t_64 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_61) (SymTerm.app1 (Fn1.pnot) (t_60))) (t_60)
def t_65 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_62) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_57)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_56) (SymTerm.app1 (Fn1.pnot) (t_55))) (t_64)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_55) (t_64))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_54) (t_58))))
def t_66 : SymTerm := SymTerm.app2 (Fn2.readOf 0 318 0) (t_58) (SymTerm.var (Var.iter 0))
def t_67 : SymTerm := SymTerm.app3 (Fn3.selp) (t_65) (t_66) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_50))
def t_68 : SymTerm := SymTerm.app3 (Fn3.selp) (t_63) (SymTerm.app2 (Fn2.readOf 0 141 0) (t_54) (SymTerm.var (Var.iter 0))) (t_67)
def t_69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_49) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 80))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 369 0)) (SymTerm.const 20))
def t_70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_69) (SymTerm.const 0)
def t_71 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_70) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.const 2)
def t_72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_70) (SymTerm.const 20)
def t_73 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_71) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_72) (SymTerm.const 2))
def t_74 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_73) (SymTerm.const 31))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_73) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_73) (SymTerm.const 2)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_73) (SymTerm.const 2)) (SymTerm.const 12))) (t_69))
def t_75 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_73) (SymTerm.var (Var.tid))) (t_74)
def t_76 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_74) (t_75)
def t_77 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_71) (SymTerm.const 1)) (t_72)
def t_78 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_77) (SymTerm.const 7)
def t_79 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_77) (SymTerm.const 31)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_78) (SymTerm.var (Var.param 444 (Width.w32)))))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_77) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_78) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_77) (SymTerm.const 1)) (SymTerm.const 508))) (t_69))
def t_80 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_77) (SymTerm.var (Var.tid))) (t_79)
def t_81 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_79) (t_80)
def t_82 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_76) (SymTerm.app1 (Fn1.pnot) (t_81))
def t_83 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_80) (SymTerm.app1 (Fn1.pnot) (t_79))) (t_79)
def t_84 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_81) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_76)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_75) (SymTerm.app1 (Fn1.pnot) (t_74))) (t_83)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_74) (t_83))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_73) (t_77))))
def t_85 : SymTerm := SymTerm.app2 (Fn2.readOf 0 318 0) (t_77) (SymTerm.var (Var.iter 0))
def t_86 : SymTerm := SymTerm.app3 (Fn3.selp) (t_84) (t_85) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_69))
def t_87 : SymTerm := SymTerm.app3 (Fn3.selp) (t_82) (SymTerm.app2 (Fn2.readOf 0 141 0) (t_73) (SymTerm.var (Var.iter 0))) (t_86)
def t_88 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 3) (SymTerm.const 0)
def t_89 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 369 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_88)
def t_90 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_1)
def t_91 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_2)
def t_92 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_7) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_90) (t_91))
def t_93 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (t_91))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)))) (SymTerm.const 2))
def t_94 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t_90) (SymTerm.var (Var.param 204 (Width.w32))))
def t_95 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_94) (SymTerm.const 4)
def t_96 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_93) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t_95))
def t_97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_96) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_94) (SymTerm.const 12))
def t_98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_97) (SymTerm.const 4)
def t_99 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_98)
def t_100 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_99)
def t_101 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 2) (SymTerm.const 0)
def t_102 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 369 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_101)
def t_103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_96) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_94) (SymTerm.const 3))
def t_104 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_103) (SymTerm.const 4)
def t_105 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_104)
def t_106 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_105)
def t_107 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 1) (SymTerm.const 0)
def t_108 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 369 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_107)
def t_109 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_94) (SymTerm.const 2)
def t_110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_96) (t_109)
def t_111 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_110) (SymTerm.const 4)
def t_112 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_111)
def t_113 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_112)
def t_114 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 0) (SymTerm.const 0)
def t_115 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 369 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_114)
def t_116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_96) (SymTerm.const 4)
def t_117 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_116)
def t_118 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_117)
def t_119 : SymTerm := SymTerm.app2 (Fn2.carried 366 3 384) (SymTerm.var (Var.tid)) (t_48)
def t_120 : SymTerm := SymTerm.app3 (Fn3.selp) (t_47) (SymTerm.const 0) (t_119)
def t_121 : SymTerm := SymTerm.app2 (Fn2.readOf 0 415 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_122 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t_47) (t_93) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_93) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_48) (t_95)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t_109))
def t_123 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_122) (SymTerm.const 4)
def t_124 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_123)
def t_125 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_124)
def t_126 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 3)
def t_127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (t_126)) (SymTerm.const 1)) (SymTerm.const 1)
def t_128 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_97)
def t_129 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_128)
def t_130 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_103)
def t_131 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_130)
def t_132 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_110)
def t_133 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_132)
def t_134 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_96)
def t_135 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_134)
def t_136 : SymTerm := SymTerm.app2 (Fn2.carried 366 3 385) (SymTerm.var (Var.tid)) (t_48)
def t_137 : SymTerm := SymTerm.app3 (Fn3.selp) (t_47) (SymTerm.const 0) (t_136)
def t_138 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_122)
def t_139 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_138)
def t_140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_97) (SymTerm.const 12)
def t_141 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_140)
def t_142 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_141)
def t_143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_103) (SymTerm.const 12)
def t_144 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_143)
def t_145 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_144)
def t_146 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_110) (SymTerm.const 12)
def t_147 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_146)
def t_148 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_147)
def t_149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_96) (SymTerm.const 12)
def t_150 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_149)
def t_151 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_150)
def t_152 : SymTerm := SymTerm.app2 (Fn2.carried 366 3 382) (SymTerm.var (Var.tid)) (t_48)
def t_153 : SymTerm := SymTerm.app3 (Fn3.selp) (t_47) (SymTerm.const 0) (t_152)
def t_154 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_122) (SymTerm.const 12)
def t_155 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_154)
def t_156 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_155)
def t_157 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_97) (SymTerm.const 8)
def t_158 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_157)
def t_159 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_158)
def t_160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_103) (SymTerm.const 8)
def t_161 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_160)
def t_162 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_161)
def t_163 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_110) (SymTerm.const 8)
def t_164 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_163)
def t_165 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_164)
def t_166 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_96) (SymTerm.const 8)
def t_167 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_166)
def t_168 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_167)
def t_169 : SymTerm := SymTerm.app2 (Fn2.carried 366 3 383) (SymTerm.var (Var.tid)) (t_48)
def t_170 : SymTerm := SymTerm.app3 (Fn3.selp) (t_47) (SymTerm.const 0) (t_169)
def t_171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_122) (SymTerm.const 8)
def t_172 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_171)
def t_173 : SymTerm := SymTerm.app3 (Fn3.selp) (t_92) (SymTerm.const 0) (t_172)
def t_174 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 999)) (SymTerm.const 0))
def t_175 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)
def t_176 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_91) (t_7)) (t_90))
def t_177 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 1)
def t_178 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t_126) (SymTerm.const 0)
def t_179 : SymTerm := SymTerm.app2 (Fn2.carried 412 3 384) (SymTerm.var (Var.tid)) (t_127)
def t_180 : SymTerm := SymTerm.app3 (Fn3.selp) (t_178) (t_120) (t_179)
def t_181 : SymTerm := SymTerm.app3 (Fn3.selp) (t_177) (SymTerm.const 0) (t_180)
def t_182 : SymTerm := SymTerm.app2 (Fn2.carried 412 3 385) (SymTerm.var (Var.tid)) (t_127)
def t_183 : SymTerm := SymTerm.app3 (Fn3.selp) (t_178) (t_137) (t_182)
def t_184 : SymTerm := SymTerm.app3 (Fn3.selp) (t_177) (SymTerm.const 0) (t_183)
def t_185 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_181) (t_184)
def t_186 : SymTerm := SymTerm.app2 (Fn2.carried 412 3 382) (SymTerm.var (Var.tid)) (t_127)
def t_187 : SymTerm := SymTerm.app3 (Fn3.selp) (t_178) (t_153) (t_186)
def t_188 : SymTerm := SymTerm.app3 (Fn3.selp) (t_177) (SymTerm.const 0) (t_187)
def t_189 : SymTerm := SymTerm.app2 (Fn2.carried 412 3 383) (SymTerm.var (Var.tid)) (t_127)
def t_190 : SymTerm := SymTerm.app3 (Fn3.selp) (t_178) (t_170) (t_189)
def t_191 : SymTerm := SymTerm.app3 (Fn3.selp) (t_177) (SymTerm.const 0) (t_190)
def t_192 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_188) (t_191)

def rd_0 : ReadDefSummary :=
  { group := 0, site := 141, part := 0, depth := 0,
    indices := [],
    body := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_0) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_3) (t_4)) (SymTerm.const 4286578688) (SymTerm.app2 (Fn2.readOf 0 133 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))),
    reads := [] }
def rd_1 : ReadDefSummary :=
  { group := 0, site := 133, part := 0, depth := 0,
    indices := [],
    body := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_5),
    reads := [
      { addr := t_5, width := Width.w32, span := 1, view := 1 }
    ] }
def rd_2 : ReadDefSummary :=
  { group := 0, site := 318, part := 0, depth := 0,
    indices := [],
    body := t_35,
    reads := [] }
def rd_3 : ReadDefSummary :=
  { group := 0, site := 151, part := 0, depth := 0,
    indices := [],
    body := t_46,
    reads := [] }
def rd_4 : ReadDefSummary :=
  { group := 0, site := 415, part := 0, depth := 0,
    indices := [],
    body := t_68,
    reads := [] }
def fd_0 : ReadDefSummary :=
  { group := 0, site := 369, part := 0, depth := 0,
    indices := [Var.partIndex 369 0],
    body := t_87,
    reads := [] }
def fold_0 : FoldSummary :=
  { group := 0, site := 366, reg := (3, 384), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_100) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_106) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_113) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_115) (t_118) (SymTerm.app2 (Fn2.carried 366 3 384) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_48),
    reads := [
      { addr := t_98, width := Width.w32, span := 1, view := 0 },
      { addr := t_104, width := Width.w32, span := 1, view := 0 },
      { addr := t_111, width := Width.w32, span := 1, view := 0 },
      { addr := t_116, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_1 : FoldSummary :=
  { group := 0, site := 412, reg := (3, 384), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_120,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_121) (t_125) (SymTerm.app2 (Fn2.carried 412 3 384) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_127),
    reads := [
      { addr := t_123, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_2 : FoldSummary :=
  { group := 0, site := 366, reg := (3, 385), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_129) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_131) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_133) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_115) (t_135) (SymTerm.app2 (Fn2.carried 366 3 385) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_48),
    reads := [
      { addr := t_97, width := Width.w32, span := 1, view := 0 },
      { addr := t_103, width := Width.w32, span := 1, view := 0 },
      { addr := t_110, width := Width.w32, span := 1, view := 0 },
      { addr := t_96, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_3 : FoldSummary :=
  { group := 0, site := 412, reg := (3, 385), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_137,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_121) (t_139) (SymTerm.app2 (Fn2.carried 412 3 385) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_127),
    reads := [
      { addr := t_122, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_4 : FoldSummary :=
  { group := 0, site := 366, reg := (3, 382), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_142) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_145) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_148) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_115) (t_151) (SymTerm.app2 (Fn2.carried 366 3 382) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_48),
    reads := [
      { addr := t_140, width := Width.w32, span := 1, view := 0 },
      { addr := t_143, width := Width.w32, span := 1, view := 0 },
      { addr := t_146, width := Width.w32, span := 1, view := 0 },
      { addr := t_149, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_5 : FoldSummary :=
  { group := 0, site := 412, reg := (3, 382), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_153,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_121) (t_156) (SymTerm.app2 (Fn2.carried 412 3 382) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_127),
    reads := [
      { addr := t_154, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_6 : FoldSummary :=
  { group := 0, site := 366, reg := (3, 383), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_159) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_162) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_165) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_115) (t_168) (SymTerm.app2 (Fn2.carried 366 3 383) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_48),
    reads := [
      { addr := t_157, width := Width.w32, span := 1, view := 0 },
      { addr := t_160, width := Width.w32, span := 1, view := 0 },
      { addr := t_163, width := Width.w32, span := 1, view := 0 },
      { addr := t_166, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_7 : FoldSummary :=
  { group := 0, site := 412, reg := (3, 383), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_170,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_121) (t_173) (SymTerm.app2 (Fn2.carried 412 3 383) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_127),
    reads := [
      { addr := t_171, width := Width.w32, span := 1, view := 0 }
    ] }
def w_0 : WriteSummary :=
  { site := 304, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_174) (t_175),
    ptxValue := t_34,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_1 : WriteSummary :=
  { site := 296, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_174) (SymTerm.app1 (Fn1.pnot) (t_175))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_91) (t_36)) (t_90))),
    ptxValue := t_34,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_2 : WriteSummary :=
  { site := 456, outputView := 0, outputName := "output.o", span := 2,
    guard := t_176,
    ptxValue := t_185,
    ptxReads := [],
    tolerance := some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_3 : WriteSummary :=
  { site := 456, outputView := 0, outputName := "output.o", span := 2,
    guard := t_176,
    ptxValue := t_192,
    ptxReads := [],
    tolerance := some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ)) }

set_option maxRecDepth 200000 in
def summary : KernelNumericsSummary :=
  { ntid := 128
    inputViews := [
    { position := 0, name := "input.oaccum", fmt := some .fp32, intInfo := none },
    { position := 1, name := "input.softmax_lseaccum", fmt := some .fp32, intInfo := none }
  ]
    inputRanges := [
    ("input.oaccum", { lo := (-6 : ℚ), hi := 6, negInf := false }),
    ("input.softmax_lseaccum", { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true })
  ]
    floatParams := []
    intParams := [
    (204, Width.w32, 128, 128),
    (192, Width.w32, 128, 128),
    (444, Width.w32, 2, 8)
  ]
    sregRanges := [
    (SReg.nctaidX, 1, 2147483647),
    (SReg.ctaidX, 0, 2147483646),
    (SReg.nctaidY, 1, 1),
    (SReg.ctaidY, 0, 0),
    (SReg.nctaidZ, 1, 1),
    (SReg.ctaidZ, 0, 0)
  ]
    readDefs := [rd_0, rd_1, rd_2, rd_3, rd_4]
    familyDefs := [fd_0]
    folds := [fold_0, fold_1, fold_2, fold_3, fold_4, fold_5, fold_6, fold_7]
    writes := [w_0, w_1, w_2, w_3] }

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_fe97c4e96a.Numerics
