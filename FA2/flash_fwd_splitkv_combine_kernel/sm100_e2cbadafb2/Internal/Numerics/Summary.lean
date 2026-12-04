import Reconstruct.Numerics.Core

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `flash_fwd_splitkv_combine_kernel` (sm100, `sm100_e2cbadafb2`).
- Lowered module: `Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm100.flash_fwd_split_hdim128_bf16_sm80`
- PTX: `compiled/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_split_hdim128_bf16_sm80/sm100/flash_fwd_split_hdim128_bf16_sm80.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_e2cbadafb2.Numerics

def t_0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
def t_1 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 176 (Width.w32))))
def t_2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2))
def t_3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t_1) (t_2)
def t_4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3)
def t_5 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t_4)
def t_6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_2) (t_5)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_1) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t_0)))) (SymTerm.const 2))
def t_7 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 15)) (SymTerm.const 4286578688) (SymTerm.app2 (Fn2.readOf 0 151 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))
def t_8 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
def t_9 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.const 5)
def t_10 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_9) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 31))
def t_11 : SymTerm := substTid (t_10) (t_7)
def t_12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_9) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)) (SymTerm.const 31))
def t_13 : SymTerm := substTid (t_12) (t_7)
def t_14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_12) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_12) (SymTerm.const 2)) (SymTerm.const 31))
def t_15 : SymTerm := substTid (t_14) (t_7)
def t_16 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_7) (t_11)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_13) (t_15))
def t_17 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) false (FTy.f32) false) (t_16) (SymTerm.const 4286578688)) (SymTerm.const 0) (t_16)
def t_18 : SymTerm := substTid (t_10) (t_17)
def t_19 : SymTerm := substTid (t_12) (t_17)
def t_20 : SymTerm := substTid (t_14) (t_17)
def t_21 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_7) (t_17)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_11) (t_18)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_13) (t_19)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_15) (t_20)) (SymTerm.const 1069066811))))
def t_22 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) true (FTy.f32) false) (t_21) (SymTerm.const 0)) (SymTerm.const 2139095040) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.lg2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (t_21)) (SymTerm.const 1060205080) (t_17))
def t_23 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_7) (t_22)) (SymTerm.const 1069066811))
def t_24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_4) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_0) (SymTerm.const 2))
def t_25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_24) (SymTerm.const 0)
def t_26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_25) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_25) (SymTerm.const 20)) (SymTerm.const 2))
def t_27 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_26) (SymTerm.const 2)
def t_28 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_26) (SymTerm.const 15))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_26) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_27) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_26) (SymTerm.const 2)) (SymTerm.const 12))) (t_24))
def t_29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_28) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_26) (SymTerm.var (Var.tid))) (t_28))
def t_30 : SymTerm := SymTerm.app2 (Fn2.readOf 0 134 0) (t_26) (SymTerm.var (Var.iter 0))
def t_31 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_26) (SymTerm.const 3)))) (SymTerm.const 4286578688) (t_30)
def t_32 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_27) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (t_31)
def t_33 : SymTerm := SymTerm.app3 (Fn3.selp) (t_29) (t_32) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_24))
def t_34 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 4)
def t_35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 2147483644))) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 1)
def t_36 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_8) (SymTerm.const 2)
def t_37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 0) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_34) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t_35) (SymTerm.const 4))) (SymTerm.const 20) (t_36))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 20))
def t_38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_37) (SymTerm.const 0)
def t_39 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_38) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.const 2)
def t_40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_38) (SymTerm.const 20)
def t_41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_39) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_40) (SymTerm.const 2))
def t_42 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_41) (SymTerm.const 15))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_41) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_41) (SymTerm.const 2)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_41) (SymTerm.const 2)) (SymTerm.const 12))) (t_37))
def t_43 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_41) (SymTerm.var (Var.tid))) (t_42)
def t_44 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_42) (t_43)
def t_45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_39) (t_40)
def t_46 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_45) (SymTerm.const 3)
def t_47 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_45) (SymTerm.const 15)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_46) (SymTerm.var (Var.param 444 (Width.w32)))))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_45) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_46) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_45) (SymTerm.const 1020))) (t_37))
def t_48 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_45) (SymTerm.var (Var.tid))) (t_47)
def t_49 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_47) (t_48)
def t_50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_44) (SymTerm.app1 (Fn1.pnot) (t_49))
def t_51 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_48) (SymTerm.app1 (Fn1.pnot) (t_47))) (t_47)
def t_52 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_49) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_44)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_43) (SymTerm.app1 (Fn1.pnot) (t_42))) (t_51)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_42) (t_51))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_41) (t_45))))
def t_53 : SymTerm := SymTerm.app2 (Fn2.readOf 0 305 0) (t_45) (SymTerm.var (Var.iter 0))
def t_54 : SymTerm := SymTerm.app3 (Fn3.selp) (t_52) (t_53) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_37))
def t_55 : SymTerm := SymTerm.app3 (Fn3.selp) (t_50) (SymTerm.app2 (Fn2.readOf 0 142 0) (t_41) (SymTerm.var (Var.iter 0))) (t_54)
def t_56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_36) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 80))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 356 0)) (SymTerm.const 20))
def t_57 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_56) (SymTerm.const 0)
def t_58 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_57) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.const 2)
def t_59 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_57) (SymTerm.const 20)
def t_60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_58) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_59) (SymTerm.const 2))
def t_61 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_60) (SymTerm.const 15))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_60) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_60) (SymTerm.const 2)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_60) (SymTerm.const 2)) (SymTerm.const 12))) (t_56))
def t_62 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_60) (SymTerm.var (Var.tid))) (t_61)
def t_63 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_61) (t_62)
def t_64 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_58) (t_59)
def t_65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_64) (SymTerm.const 3)
def t_66 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_64) (SymTerm.const 15)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_65) (SymTerm.var (Var.param 444 (Width.w32)))))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_64) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_65) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_64) (SymTerm.const 1020))) (t_56))
def t_67 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_64) (SymTerm.var (Var.tid))) (t_66)
def t_68 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_66) (t_67)
def t_69 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_63) (SymTerm.app1 (Fn1.pnot) (t_68))
def t_70 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_67) (SymTerm.app1 (Fn1.pnot) (t_66))) (t_66)
def t_71 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_68) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_63)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_62) (SymTerm.app1 (Fn1.pnot) (t_61))) (t_70)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_61) (t_70))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_60) (t_64))))
def t_72 : SymTerm := SymTerm.app2 (Fn2.readOf 0 305 0) (t_64) (SymTerm.var (Var.iter 0))
def t_73 : SymTerm := SymTerm.app3 (Fn3.selp) (t_71) (t_72) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_56))
def t_74 : SymTerm := SymTerm.app3 (Fn3.selp) (t_69) (SymTerm.app2 (Fn2.readOf 0 142 0) (t_60) (SymTerm.var (Var.iter 0))) (t_73)
def t_75 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 3) (SymTerm.const 0)
def t_76 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 356 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_75)
def t_77 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_1)
def t_78 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_2)
def t_79 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_77) (t_78))
def t_80 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (t_78))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)))) (SymTerm.const 2))
def t_81 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t_77) (SymTerm.var (Var.param 204 (Width.w32))))
def t_82 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_81) (SymTerm.const 4)
def t_83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_80) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t_82))
def t_84 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_83) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_81) (SymTerm.const 12))
def t_85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_84) (SymTerm.const 4)
def t_86 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_85)
def t_87 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_86)
def t_88 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 2) (SymTerm.const 0)
def t_89 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 356 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_88)
def t_90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_83) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_81) (SymTerm.const 3))
def t_91 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_90) (SymTerm.const 4)
def t_92 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_91)
def t_93 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_92)
def t_94 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 1) (SymTerm.const 0)
def t_95 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 356 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_94)
def t_96 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_81) (SymTerm.const 2)
def t_97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_83) (t_96)
def t_98 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_97) (SymTerm.const 4)
def t_99 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_98)
def t_100 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_99)
def t_101 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 0) (SymTerm.const 0)
def t_102 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 356 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_101)
def t_103 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_83) (SymTerm.const 4)
def t_104 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_103)
def t_105 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_104)
def t_106 : SymTerm := SymTerm.app2 (Fn2.carried 353 3 374) (SymTerm.var (Var.tid)) (t_35)
def t_107 : SymTerm := SymTerm.app3 (Fn3.selp) (t_34) (SymTerm.const 0) (t_106)
def t_108 : SymTerm := SymTerm.app2 (Fn2.readOf 0 402 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_109 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t_34) (t_80) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_80) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_35) (t_82)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t_96))
def t_110 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_109) (SymTerm.const 4)
def t_111 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_110)
def t_112 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_111)
def t_113 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 3)
def t_114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (t_113)) (SymTerm.const 1)) (SymTerm.const 1)
def t_115 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_84)
def t_116 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_115)
def t_117 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_90)
def t_118 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_117)
def t_119 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_97)
def t_120 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_119)
def t_121 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_83)
def t_122 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_121)
def t_123 : SymTerm := SymTerm.app2 (Fn2.carried 353 3 375) (SymTerm.var (Var.tid)) (t_35)
def t_124 : SymTerm := SymTerm.app3 (Fn3.selp) (t_34) (SymTerm.const 0) (t_123)
def t_125 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_109)
def t_126 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_125)
def t_127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_84) (SymTerm.const 12)
def t_128 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_127)
def t_129 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_128)
def t_130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_90) (SymTerm.const 12)
def t_131 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_130)
def t_132 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_131)
def t_133 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_97) (SymTerm.const 12)
def t_134 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_133)
def t_135 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_134)
def t_136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_83) (SymTerm.const 12)
def t_137 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_136)
def t_138 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_137)
def t_139 : SymTerm := SymTerm.app2 (Fn2.carried 353 3 372) (SymTerm.var (Var.tid)) (t_35)
def t_140 : SymTerm := SymTerm.app3 (Fn3.selp) (t_34) (SymTerm.const 0) (t_139)
def t_141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_109) (SymTerm.const 12)
def t_142 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_141)
def t_143 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_142)
def t_144 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_84) (SymTerm.const 8)
def t_145 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_144)
def t_146 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_145)
def t_147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_90) (SymTerm.const 8)
def t_148 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_147)
def t_149 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_148)
def t_150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_97) (SymTerm.const 8)
def t_151 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_150)
def t_152 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_151)
def t_153 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_83) (SymTerm.const 8)
def t_154 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_153)
def t_155 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_154)
def t_156 : SymTerm := SymTerm.app2 (Fn2.carried 353 3 373) (SymTerm.var (Var.tid)) (t_35)
def t_157 : SymTerm := SymTerm.app3 (Fn3.selp) (t_34) (SymTerm.const 0) (t_156)
def t_158 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_109) (SymTerm.const 8)
def t_159 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_158)
def t_160 : SymTerm := SymTerm.app3 (Fn3.selp) (t_79) (SymTerm.const 0) (t_159)
def t_161 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1011)) (SymTerm.const 0))
def t_162 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)
def t_163 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_78) (t_8)) (t_77))
def t_164 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 1)
def t_165 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t_113) (SymTerm.const 0)
def t_166 : SymTerm := SymTerm.app2 (Fn2.carried 399 3 374) (SymTerm.var (Var.tid)) (t_114)
def t_167 : SymTerm := SymTerm.app3 (Fn3.selp) (t_165) (t_107) (t_166)
def t_168 : SymTerm := SymTerm.app3 (Fn3.selp) (t_164) (SymTerm.const 0) (t_167)
def t_169 : SymTerm := SymTerm.app2 (Fn2.carried 399 3 375) (SymTerm.var (Var.tid)) (t_114)
def t_170 : SymTerm := SymTerm.app3 (Fn3.selp) (t_165) (t_124) (t_169)
def t_171 : SymTerm := SymTerm.app3 (Fn3.selp) (t_164) (SymTerm.const 0) (t_170)
def t_172 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_168) (t_171)
def t_173 : SymTerm := SymTerm.app2 (Fn2.carried 399 3 372) (SymTerm.var (Var.tid)) (t_114)
def t_174 : SymTerm := SymTerm.app3 (Fn3.selp) (t_165) (t_140) (t_173)
def t_175 : SymTerm := SymTerm.app3 (Fn3.selp) (t_164) (SymTerm.const 0) (t_174)
def t_176 : SymTerm := SymTerm.app2 (Fn2.carried 399 3 373) (SymTerm.var (Var.tid)) (t_114)
def t_177 : SymTerm := SymTerm.app3 (Fn3.selp) (t_165) (t_157) (t_176)
def t_178 : SymTerm := SymTerm.app3 (Fn3.selp) (t_164) (SymTerm.const 0) (t_177)
def t_179 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_175) (t_178)

def rd_0 : ReadDefSummary :=
  { group := 0, site := 142, part := 0, depth := 0,
    indices := [],
    body := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_0) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_3) (t_5)) (SymTerm.const 4286578688) (SymTerm.app2 (Fn2.readOf 0 134 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))),
    reads := [] }
def rd_1 : ReadDefSummary :=
  { group := 0, site := 134, part := 0, depth := 0,
    indices := [],
    body := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_6),
    reads := [
      { addr := t_6, width := Width.w32, span := 1, view := 1 }
    ] }
def rd_2 : ReadDefSummary :=
  { group := 0, site := 305, part := 0, depth := 0,
    indices := [],
    body := t_23,
    reads := [] }
def rd_3 : ReadDefSummary :=
  { group := 0, site := 151, part := 0, depth := 0,
    indices := [],
    body := t_33,
    reads := [] }
def rd_4 : ReadDefSummary :=
  { group := 0, site := 402, part := 0, depth := 0,
    indices := [],
    body := t_55,
    reads := [] }
def fd_0 : ReadDefSummary :=
  { group := 0, site := 356, part := 0, depth := 0,
    indices := [Var.partIndex 356 0],
    body := t_74,
    reads := [] }
def fold_0 : FoldSummary :=
  { group := 0, site := 353, reg := (3, 374), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_76) (t_87) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_93) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_95) (t_100) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_105) (SymTerm.app2 (Fn2.carried 353 3 374) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_35),
    reads := [
      { addr := t_85, width := Width.w32, span := 1, view := 0 },
      { addr := t_91, width := Width.w32, span := 1, view := 0 },
      { addr := t_98, width := Width.w32, span := 1, view := 0 },
      { addr := t_103, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_1 : FoldSummary :=
  { group := 0, site := 399, reg := (3, 374), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_107,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_112) (SymTerm.app2 (Fn2.carried 399 3 374) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_114),
    reads := [
      { addr := t_110, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_2 : FoldSummary :=
  { group := 0, site := 353, reg := (3, 375), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_76) (t_116) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_118) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_95) (t_120) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_122) (SymTerm.app2 (Fn2.carried 353 3 375) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_35),
    reads := [
      { addr := t_84, width := Width.w32, span := 1, view := 0 },
      { addr := t_90, width := Width.w32, span := 1, view := 0 },
      { addr := t_97, width := Width.w32, span := 1, view := 0 },
      { addr := t_83, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_3 : FoldSummary :=
  { group := 0, site := 399, reg := (3, 375), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_124,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_126) (SymTerm.app2 (Fn2.carried 399 3 375) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_114),
    reads := [
      { addr := t_109, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_4 : FoldSummary :=
  { group := 0, site := 353, reg := (3, 372), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_76) (t_129) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_132) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_95) (t_135) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_138) (SymTerm.app2 (Fn2.carried 353 3 372) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_35),
    reads := [
      { addr := t_127, width := Width.w32, span := 1, view := 0 },
      { addr := t_130, width := Width.w32, span := 1, view := 0 },
      { addr := t_133, width := Width.w32, span := 1, view := 0 },
      { addr := t_136, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_5 : FoldSummary :=
  { group := 0, site := 399, reg := (3, 372), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_140,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_143) (SymTerm.app2 (Fn2.carried 399 3 372) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_114),
    reads := [
      { addr := t_141, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_6 : FoldSummary :=
  { group := 0, site := 353, reg := (3, 373), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_76) (t_146) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_149) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_95) (t_152) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_155) (SymTerm.app2 (Fn2.carried 353 3 373) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_35),
    reads := [
      { addr := t_144, width := Width.w32, span := 1, view := 0 },
      { addr := t_147, width := Width.w32, span := 1, view := 0 },
      { addr := t_150, width := Width.w32, span := 1, view := 0 },
      { addr := t_153, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_7 : FoldSummary :=
  { group := 0, site := 399, reg := (3, 373), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_157,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_108) (t_160) (SymTerm.app2 (Fn2.carried 399 3 373) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_114),
    reads := [
      { addr := t_158, width := Width.w32, span := 1, view := 0 }
    ] }
def w_0 : WriteSummary :=
  { site := 292, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_161) (t_162),
    ptxValue := t_22,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_1 : WriteSummary :=
  { site := 284, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_161) (SymTerm.app1 (Fn1.pnot) (t_162))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_78) (t_0)) (t_77))),
    ptxValue := t_22,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_2 : WriteSummary :=
  { site := 443, outputView := 0, outputName := "output.o", span := 2,
    guard := t_163,
    ptxValue := t_172,
    ptxReads := [],
    tolerance := some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_3 : WriteSummary :=
  { site := 443, outputView := 0, outputName := "output.o", span := 2,
    guard := t_163,
    ptxValue := t_179,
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
    (444, Width.w32, 2, 4)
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

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_e2cbadafb2.Numerics
