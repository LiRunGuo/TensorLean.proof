import Reconstruct.Numerics.Core

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `flash_fwd_splitkv_combine_kernel` (sm90, `a08a5c0632`).
- Lowered module: `Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm90.flash_fwd_split_hdim128_bf16_sm80`
- PTX: `compiled/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_split_hdim128_bf16_sm80/sm90/flash_fwd_split_hdim128_bf16_sm80.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace FA_2.flash_fwd_splitkv_combine_kernel.a08a5c0632.Numerics

def t_0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
def t_1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_0) (SymTerm.const 27))
def t_2 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_1) (SymTerm.const 5)
def t_3 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_2) (SymTerm.const 2)
def t_4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_3) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 20))
def t_5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_4) (SymTerm.const 0)
def t_6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_5) (SymTerm.const 20)) (SymTerm.const 4)
def t_7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_5) (SymTerm.const 20)
def t_8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_6) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_7) (SymTerm.const 2))
def t_9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.const 31)) (SymTerm.const 30))
def t_10 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_8) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_9) (SymTerm.const 2)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_9) (SymTerm.const 4294967292))) (SymTerm.const 2))) (t_4))
def t_11 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_8) (SymTerm.var (Var.tid))) (t_10)
def t_12 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_10) (t_11)
def t_13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_6) (SymTerm.const 5)) (t_7)
def t_14 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_13) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_13) (SymTerm.const 31)) (SymTerm.const 27))
def t_15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_13) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_14) (SymTerm.const 4294967264))
def t_16 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_13) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t_15) (SymTerm.var (Var.param 444 (Width.w32))))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_13) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_15) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_14) (SymTerm.const 5)) (SymTerm.const 2))) (t_4))
def t_17 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_13) (SymTerm.var (Var.tid))) (t_16)
def t_18 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_16) (t_17)
def t_19 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_12) (SymTerm.app1 (Fn1.pnot) (t_18))
def t_20 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_17) (SymTerm.app1 (Fn1.pnot) (t_16))) (t_16)
def t_21 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_18) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_12)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_11) (SymTerm.app1 (Fn1.pnot) (t_10))) (t_20)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_10) (t_20))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_8) (t_13))))
def t_22 : SymTerm := SymTerm.app2 (Fn2.readOf 0 433 0) (t_13) (SymTerm.var (Var.iter 0))
def t_23 : SymTerm := SymTerm.app3 (Fn3.selp) (t_21) (t_22) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_4))
def t_24 : SymTerm := SymTerm.app3 (Fn3.selp) (t_19) (SymTerm.app2 (Fn2.readOf 0 143 0) (t_8) (SymTerm.var (Var.iter 0))) (t_23)
def t_25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_0) (SymTerm.const 30))
def t_26 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_25) (SymTerm.const 2)
def t_27 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 176 (Width.w32)))) (SymTerm.var (Var.param 180 (Width.w32))))
def t_28 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2))
def t_29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t_27) (t_28)
def t_30 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_25) (SymTerm.const 4294967292)))
def t_31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_28) (t_30)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_27) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t_26)))) (SymTerm.const 2))
def t_32 : SymTerm := SymTerm.app2 (Fn2.readOf 0 162 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_33 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)) (SymTerm.const 5)
def t_34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_33) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16)) (SymTerm.const 31))
def t_35 : SymTerm := substTid (t_34) (t_32)
def t_36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_33) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 8)) (SymTerm.const 31))
def t_37 : SymTerm := substTid (t_36) (t_32)
def t_38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_36) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_36) (SymTerm.const 16)) (SymTerm.const 31))
def t_39 : SymTerm := substTid (t_38) (t_32)
def t_40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_33) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)) (SymTerm.const 31))
def t_41 : SymTerm := substTid (t_40) (t_32)
def t_42 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_40) (SymTerm.const 5)) (SymTerm.const 5)
def t_43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_42) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_40) (SymTerm.const 16)) (SymTerm.const 31))
def t_44 : SymTerm := substTid (t_43) (t_32)
def t_45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_42) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_40) (SymTerm.const 8)) (SymTerm.const 31))
def t_46 : SymTerm := substTid (t_45) (t_32)
def t_47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_45) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_45) (SymTerm.const 16)) (SymTerm.const 31))
def t_48 : SymTerm := substTid (t_47) (t_32)
def t_49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_33) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 31))
def t_50 : SymTerm := substTid (t_49) (t_32)
def t_51 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_49) (SymTerm.const 5)) (SymTerm.const 5)
def t_52 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_51) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_49) (SymTerm.const 16)) (SymTerm.const 31))
def t_53 : SymTerm := substTid (t_52) (t_32)
def t_54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_51) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_49) (SymTerm.const 8)) (SymTerm.const 31))
def t_55 : SymTerm := substTid (t_54) (t_32)
def t_56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_54) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_54) (SymTerm.const 16)) (SymTerm.const 31))
def t_57 : SymTerm := substTid (t_56) (t_32)
def t_58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_51) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_49) (SymTerm.const 4)) (SymTerm.const 31))
def t_59 : SymTerm := substTid (t_58) (t_32)
def t_60 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_58) (SymTerm.const 5)) (SymTerm.const 5)
def t_61 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_60) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_58) (SymTerm.const 16)) (SymTerm.const 31))
def t_62 : SymTerm := substTid (t_61) (t_32)
def t_63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_60) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_58) (SymTerm.const 8)) (SymTerm.const 31))
def t_64 : SymTerm := substTid (t_63) (t_32)
def t_65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_63) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_63) (SymTerm.const 16)) (SymTerm.const 31))
def t_66 : SymTerm := substTid (t_65) (t_32)
def t_67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_33) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)) (SymTerm.const 31))
def t_68 : SymTerm := substTid (t_67) (t_32)
def t_69 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_67) (SymTerm.const 5)) (SymTerm.const 5)
def t_70 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_69) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_67) (SymTerm.const 16)) (SymTerm.const 31))
def t_71 : SymTerm := substTid (t_70) (t_32)
def t_72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_69) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_67) (SymTerm.const 8)) (SymTerm.const 31))
def t_73 : SymTerm := substTid (t_72) (t_32)
def t_74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_72) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_72) (SymTerm.const 16)) (SymTerm.const 31))
def t_75 : SymTerm := substTid (t_74) (t_32)
def t_76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_69) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_67) (SymTerm.const 4)) (SymTerm.const 31))
def t_77 : SymTerm := substTid (t_76) (t_32)
def t_78 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_76) (SymTerm.const 5)) (SymTerm.const 5)
def t_79 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_78) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_76) (SymTerm.const 16)) (SymTerm.const 31))
def t_80 : SymTerm := substTid (t_79) (t_32)
def t_81 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_78) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_76) (SymTerm.const 8)) (SymTerm.const 31))
def t_82 : SymTerm := substTid (t_81) (t_32)
def t_83 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_81) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_81) (SymTerm.const 16)) (SymTerm.const 31))
def t_84 : SymTerm := substTid (t_83) (t_32)
def t_85 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_69) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_67) (SymTerm.const 2)) (SymTerm.const 31))
def t_86 : SymTerm := substTid (t_85) (t_32)
def t_87 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_85) (SymTerm.const 5)) (SymTerm.const 5)
def t_88 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_87) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_85) (SymTerm.const 16)) (SymTerm.const 31))
def t_89 : SymTerm := substTid (t_88) (t_32)
def t_90 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_87) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_85) (SymTerm.const 8)) (SymTerm.const 31))
def t_91 : SymTerm := substTid (t_90) (t_32)
def t_92 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_90) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_90) (SymTerm.const 16)) (SymTerm.const 31))
def t_93 : SymTerm := substTid (t_92) (t_32)
def t_94 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_87) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_85) (SymTerm.const 4)) (SymTerm.const 31))
def t_95 : SymTerm := substTid (t_94) (t_32)
def t_96 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_94) (SymTerm.const 5)) (SymTerm.const 5)
def t_97 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_96) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_94) (SymTerm.const 16)) (SymTerm.const 31))
def t_98 : SymTerm := substTid (t_97) (t_32)
def t_99 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_96) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_94) (SymTerm.const 8)) (SymTerm.const 31))
def t_100 : SymTerm := substTid (t_99) (t_32)
def t_101 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_99) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_99) (SymTerm.const 16)) (SymTerm.const 31))
def t_102 : SymTerm := substTid (t_101) (t_32)
def t_103 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_32) (t_35)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_37) (t_39))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_41) (t_44)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_46) (t_48)))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_50) (t_53)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_55) (t_57))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_59) (t_62)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_64) (t_66))))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_68) (t_71)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_73) (t_75))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_77) (t_80)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_82) (t_84)))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_86) (t_89)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_91) (t_93))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_95) (t_98)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_100) (t_102)))))
def t_104 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) false (FTy.f32) false) (t_103) (SymTerm.const 4286578688)) (SymTerm.const 0) (t_103)
def t_105 : SymTerm := substTid (t_34) (t_104)
def t_106 : SymTerm := substTid (t_36) (t_104)
def t_107 : SymTerm := substTid (t_38) (t_104)
def t_108 : SymTerm := substTid (t_40) (t_104)
def t_109 : SymTerm := substTid (t_43) (t_104)
def t_110 : SymTerm := substTid (t_45) (t_104)
def t_111 : SymTerm := substTid (t_47) (t_104)
def t_112 : SymTerm := substTid (t_49) (t_104)
def t_113 : SymTerm := substTid (t_52) (t_104)
def t_114 : SymTerm := substTid (t_54) (t_104)
def t_115 : SymTerm := substTid (t_56) (t_104)
def t_116 : SymTerm := substTid (t_58) (t_104)
def t_117 : SymTerm := substTid (t_61) (t_104)
def t_118 : SymTerm := substTid (t_63) (t_104)
def t_119 : SymTerm := substTid (t_65) (t_104)
def t_120 : SymTerm := substTid (t_67) (t_104)
def t_121 : SymTerm := substTid (t_70) (t_104)
def t_122 : SymTerm := substTid (t_72) (t_104)
def t_123 : SymTerm := substTid (t_74) (t_104)
def t_124 : SymTerm := substTid (t_76) (t_104)
def t_125 : SymTerm := substTid (t_79) (t_104)
def t_126 : SymTerm := substTid (t_81) (t_104)
def t_127 : SymTerm := substTid (t_83) (t_104)
def t_128 : SymTerm := substTid (t_85) (t_104)
def t_129 : SymTerm := substTid (t_88) (t_104)
def t_130 : SymTerm := substTid (t_90) (t_104)
def t_131 : SymTerm := substTid (t_92) (t_104)
def t_132 : SymTerm := substTid (t_94) (t_104)
def t_133 : SymTerm := substTid (t_97) (t_104)
def t_134 : SymTerm := substTid (t_99) (t_104)
def t_135 : SymTerm := substTid (t_101) (t_104)
def t_136 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_32) (t_104)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_35) (t_105)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_37) (t_106)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_39) (t_107)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_41) (t_108)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_44) (t_109)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_46) (t_110)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_48) (t_111)) (SymTerm.const 1069066811)))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_50) (t_112)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_53) (t_113)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_55) (t_114)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_57) (t_115)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_59) (t_116)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_62) (t_117)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_64) (t_118)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_66) (t_119)) (SymTerm.const 1069066811))))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_68) (t_120)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_71) (t_121)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_73) (t_122)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_75) (t_123)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_77) (t_124)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_80) (t_125)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_82) (t_126)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_84) (t_127)) (SymTerm.const 1069066811)))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_86) (t_128)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_89) (t_129)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_91) (t_130)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_93) (t_131)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_95) (t_132)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_98) (t_133)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_100) (t_134)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_102) (t_135)) (SymTerm.const 1069066811)))))))
def t_137 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) true (FTy.f32) false) (t_136) (SymTerm.const 0)) (SymTerm.const 2139095040) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.lg2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (t_136)) (SymTerm.const 1060205080) (t_104))
def t_138 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_32) (t_137)) (SymTerm.const 1069066811))
def t_139 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_1) (SymTerm.const 4294967264))
def t_140 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_139) (SymTerm.const 20) (SymTerm.const 0)) (t_3)
def t_141 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_140) (SymTerm.const 0)
def t_142 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_141) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_141) (SymTerm.const 20)) (SymTerm.const 2))
def t_143 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_142) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_142) (SymTerm.const 31)) (SymTerm.const 30))
def t_144 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t_143) (SymTerm.const 2)
def t_145 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_142) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_143) (SymTerm.const 4294967292))
def t_146 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_142) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_144) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_145) (SymTerm.const 2))) (t_140))
def t_147 : SymTerm := SymTerm.app2 (Fn2.readOf 0 136 0) (t_142) (SymTerm.var (Var.iter 0))
def t_148 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_29) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t_145))) (SymTerm.const 4286578688) (t_147)
def t_149 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_144) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (t_148)
def t_150 : SymTerm := SymTerm.app1 (Fn1.initShared (Width.w32)) (t_140)
def t_151 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.pbin (PBin.or)) (t_146) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_142) (SymTerm.var (Var.tid))) (t_146))) (t_149) (t_150)
def t_152 : SymTerm := SymTerm.app2 (Fn2.readOf 0 479 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_153 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_27)
def t_154 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_28)
def t_155 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_2) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_153) (t_154))
def t_156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (t_154))) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_139) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_2) (SymTerm.const 7))))) (SymTerm.const 2))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t_153) (SymTerm.var (Var.param 204 (Width.w32)))) (SymTerm.const 4)))
def t_157 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w64)) (t_156)
def t_158 : SymTerm := SymTerm.app1 (Fn1.hi (PackTy.b64)) (t_157)
def t_159 : SymTerm := SymTerm.app3 (Fn3.selp) (t_155) (SymTerm.const 0) (t_158)
def t_160 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 1))) (SymTerm.const 1)
def t_161 : SymTerm := SymTerm.app1 (Fn1.lo (PackTy.b64)) (t_157)
def t_162 : SymTerm := SymTerm.app3 (Fn3.selp) (t_155) (SymTerm.const 0) (t_161)
def t_163 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_156) (SymTerm.const 8)
def t_164 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w64)) (t_163)
def t_165 : SymTerm := SymTerm.app1 (Fn1.hi (PackTy.b64)) (t_164)
def t_166 : SymTerm := SymTerm.app3 (Fn3.selp) (t_155) (SymTerm.const 0) (t_165)
def t_167 : SymTerm := SymTerm.app1 (Fn1.lo (PackTy.b64)) (t_164)
def t_168 : SymTerm := SymTerm.app3 (Fn3.selp) (t_155) (SymTerm.const 0) (t_167)
def t_169 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 127)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)) (SymTerm.const 0)))
def t_170 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)
def t_171 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_154) (t_2)) (t_153))
def t_172 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 1)
def t_173 : SymTerm := SymTerm.app2 (Fn2.carried 470 3 98) (SymTerm.var (Var.tid)) (t_160)
def t_174 : SymTerm := SymTerm.app3 (Fn3.selp) (t_172) (SymTerm.const 0) (t_173)
def t_175 : SymTerm := SymTerm.app2 (Fn2.carried 470 3 99) (SymTerm.var (Var.tid)) (t_160)
def t_176 : SymTerm := SymTerm.app3 (Fn3.selp) (t_172) (SymTerm.const 0) (t_175)
def t_177 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_174) (t_176)
def t_178 : SymTerm := SymTerm.app2 (Fn2.carried 470 3 96) (SymTerm.var (Var.tid)) (t_160)
def t_179 : SymTerm := SymTerm.app3 (Fn3.selp) (t_172) (SymTerm.const 0) (t_178)
def t_180 : SymTerm := SymTerm.app2 (Fn2.carried 470 3 97) (SymTerm.var (Var.tid)) (t_160)
def t_181 : SymTerm := SymTerm.app3 (Fn3.selp) (t_172) (SymTerm.const 0) (t_180)
def t_182 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_179) (t_181)

def rd_0 : ReadDefSummary :=
  { group := 0, site := 479, part := 0, depth := 0,
    indices := [],
    body := t_24,
    reads := [] }
def rd_1 : ReadDefSummary :=
  { group := 0, site := 143, part := 0, depth := 0,
    indices := [],
    body := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_26) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_29) (t_30)) (SymTerm.const 4286578688) (SymTerm.app2 (Fn2.readOf 0 136 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))),
    reads := [] }
def rd_2 : ReadDefSummary :=
  { group := 0, site := 136, part := 0, depth := 0,
    indices := [],
    body := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_31),
    reads := [
      { addr := t_31, width := Width.w32, span := 1, view := 1 }
    ] }
def rd_3 : ReadDefSummary :=
  { group := 0, site := 433, part := 0, depth := 0,
    indices := [],
    body := t_138,
    reads := [] }
def rd_4 : ReadDefSummary :=
  { group := 0, site := 162, part := 0, depth := 0,
    indices := [],
    body := t_151,
    reads := [] }
def fold_0 : FoldSummary :=
  { group := 0, site := 470, reg := (3, 98), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_152) (t_159) (SymTerm.app2 (Fn2.carried 470 3 98) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_160),
    reads := [
      { addr := t_156, width := Width.w64, span := 2, view := 0 }
    ] }
def fold_1 : FoldSummary :=
  { group := 0, site := 470, reg := (3, 99), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_152) (t_162) (SymTerm.app2 (Fn2.carried 470 3 99) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_160),
    reads := [
      { addr := t_156, width := Width.w64, span := 2, view := 0 }
    ] }
def fold_2 : FoldSummary :=
  { group := 0, site := 470, reg := (3, 96), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_152) (t_166) (SymTerm.app2 (Fn2.carried 470 3 96) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_160),
    reads := [
      { addr := t_163, width := Width.w64, span := 2, view := 0 }
    ] }
def fold_3 : FoldSummary :=
  { group := 0, site := 470, reg := (3, 97), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_152) (t_168) (SymTerm.app2 (Fn2.carried 470 3 97) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_160),
    reads := [
      { addr := t_163, width := Width.w64, span := 2, view := 0 }
    ] }
def w_0 : WriteSummary :=
  { site := 257, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_169) (t_170),
    ptxValue := t_137,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_1 : WriteSummary :=
  { site := 413, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_169) (SymTerm.app1 (Fn1.pnot) (t_170))) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_28) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (t_2))) (t_27))),
    ptxValue := t_137,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_2 : WriteSummary :=
  { site := 523, outputView := 0, outputName := "output.o", span := 2,
    guard := t_171,
    ptxValue := t_177,
    ptxReads := [],
    tolerance := some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_3 : WriteSummary :=
  { site := 523, outputView := 0, outputName := "output.o", span := 2,
    guard := t_171,
    ptxValue := t_182,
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
    (444, Width.w32, 2, 32)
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
    familyDefs := []
    folds := [fold_0, fold_1, fold_2, fold_3]
    writes := [w_0, w_1, w_2, w_3] }

end FA_2.flash_fwd_splitkv_combine_kernel.a08a5c0632.Numerics
