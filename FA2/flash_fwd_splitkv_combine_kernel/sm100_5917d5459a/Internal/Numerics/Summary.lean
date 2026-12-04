import Reconstruct.Numerics.Core

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `flash_fwd_splitkv_combine_kernel` (sm100, `sm100_5917d5459a`).
- Lowered module: `Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_split_hdim128_bf16_sm80.sm100.flash_fwd_split_hdim128_bf16_sm80`
- PTX: `compiled/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_fwd_split_hdim128_bf16_sm80/sm100/flash_fwd_split_hdim128_bf16_sm80.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.Numerics

def t_0 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)
def t_1 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 96 (Width.w32))) (SymTerm.var (Var.param 180 (Width.w32)))) (SymTerm.var (Var.param 176 (Width.w32))))
def t_2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 2))
def t_3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (t_1) (t_2)
def t_4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 3))
def t_5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 168 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_2) (t_4)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_1) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (t_0)))) (SymTerm.const 2))
def t_6 : SymTerm := SymTerm.app2 (Fn2.readOf 0 151 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_7 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)
def t_8 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_7) (SymTerm.const 5)
def t_9 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16)) (SymTerm.const 31))
def t_10 : SymTerm := substTid (t_9) (t_6)
def t_11 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 8)) (SymTerm.const 31))
def t_12 : SymTerm := substTid (t_11) (t_6)
def t_13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_11) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_11) (SymTerm.const 16)) (SymTerm.const 31))
def t_14 : SymTerm := substTid (t_13) (t_6)
def t_15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 4)) (SymTerm.const 31))
def t_16 : SymTerm := substTid (t_15) (t_6)
def t_17 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_15) (SymTerm.const 5)) (SymTerm.const 5)
def t_18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_17) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_15) (SymTerm.const 16)) (SymTerm.const 31))
def t_19 : SymTerm := substTid (t_18) (t_6)
def t_20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_17) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_15) (SymTerm.const 8)) (SymTerm.const 31))
def t_21 : SymTerm := substTid (t_20) (t_6)
def t_22 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_20) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_20) (SymTerm.const 16)) (SymTerm.const 31))
def t_23 : SymTerm := substTid (t_22) (t_6)
def t_24 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 2)) (SymTerm.const 31))
def t_25 : SymTerm := substTid (t_24) (t_6)
def t_26 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_24) (SymTerm.const 5)) (SymTerm.const 5)
def t_27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_26) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_24) (SymTerm.const 16)) (SymTerm.const 31))
def t_28 : SymTerm := substTid (t_27) (t_6)
def t_29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_26) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_24) (SymTerm.const 8)) (SymTerm.const 31))
def t_30 : SymTerm := substTid (t_29) (t_6)
def t_31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_29) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_29) (SymTerm.const 16)) (SymTerm.const 31))
def t_32 : SymTerm := substTid (t_31) (t_6)
def t_33 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_26) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_24) (SymTerm.const 4)) (SymTerm.const 31))
def t_34 : SymTerm := substTid (t_33) (t_6)
def t_35 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_33) (SymTerm.const 5)) (SymTerm.const 5)
def t_36 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_35) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_33) (SymTerm.const 16)) (SymTerm.const 31))
def t_37 : SymTerm := substTid (t_36) (t_6)
def t_38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_35) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_33) (SymTerm.const 8)) (SymTerm.const 31))
def t_39 : SymTerm := substTid (t_38) (t_6)
def t_40 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_38) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_38) (SymTerm.const 16)) (SymTerm.const 31))
def t_41 : SymTerm := substTid (t_40) (t_6)
def t_42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_8) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1)) (SymTerm.const 31))
def t_43 : SymTerm := substTid (t_42) (t_6)
def t_44 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_42) (SymTerm.const 5)) (SymTerm.const 5)
def t_45 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_44) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_42) (SymTerm.const 16)) (SymTerm.const 31))
def t_46 : SymTerm := substTid (t_45) (t_6)
def t_47 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_44) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_42) (SymTerm.const 8)) (SymTerm.const 31))
def t_48 : SymTerm := substTid (t_47) (t_6)
def t_49 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_47) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_47) (SymTerm.const 16)) (SymTerm.const 31))
def t_50 : SymTerm := substTid (t_49) (t_6)
def t_51 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_44) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_42) (SymTerm.const 4)) (SymTerm.const 31))
def t_52 : SymTerm := substTid (t_51) (t_6)
def t_53 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_51) (SymTerm.const 5)) (SymTerm.const 5)
def t_54 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_53) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_51) (SymTerm.const 16)) (SymTerm.const 31))
def t_55 : SymTerm := substTid (t_54) (t_6)
def t_56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_53) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_51) (SymTerm.const 8)) (SymTerm.const 31))
def t_57 : SymTerm := substTid (t_56) (t_6)
def t_58 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_56) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_56) (SymTerm.const 16)) (SymTerm.const 31))
def t_59 : SymTerm := substTid (t_58) (t_6)
def t_60 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_44) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_42) (SymTerm.const 2)) (SymTerm.const 31))
def t_61 : SymTerm := substTid (t_60) (t_6)
def t_62 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_60) (SymTerm.const 5)) (SymTerm.const 5)
def t_63 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_62) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_60) (SymTerm.const 16)) (SymTerm.const 31))
def t_64 : SymTerm := substTid (t_63) (t_6)
def t_65 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_62) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_60) (SymTerm.const 8)) (SymTerm.const 31))
def t_66 : SymTerm := substTid (t_65) (t_6)
def t_67 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_65) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_65) (SymTerm.const 16)) (SymTerm.const 31))
def t_68 : SymTerm := substTid (t_67) (t_6)
def t_69 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_62) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_60) (SymTerm.const 4)) (SymTerm.const 31))
def t_70 : SymTerm := substTid (t_69) (t_6)
def t_71 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_69) (SymTerm.const 5)) (SymTerm.const 5)
def t_72 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_71) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_69) (SymTerm.const 16)) (SymTerm.const 31))
def t_73 : SymTerm := substTid (t_72) (t_6)
def t_74 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (t_71) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_69) (SymTerm.const 8)) (SymTerm.const 31))
def t_75 : SymTerm := substTid (t_74) (t_6)
def t_76 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_74) (SymTerm.const 5)) (SymTerm.const 5)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.b, width := Width.w32 }) (t_74) (SymTerm.const 16)) (SymTerm.const 31))
def t_77 : SymTerm := substTid (t_76) (t_6)
def t_78 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_6) (t_10)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_12) (t_14))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_16) (t_19)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_21) (t_23)))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_25) (t_28)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_30) (t_32))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_34) (t_37)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_39) (t_41))))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_43) (t_46)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_48) (t_50))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_52) (t_55)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_57) (t_59)))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_61) (t_64)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_66) (t_68))) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_70) (t_73)) (SymTerm.app2 (Fn2.fbin (FBin.max) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_75) (t_77)))))
def t_79 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) false (FTy.f32) false) (t_78) (SymTerm.const 4286578688)) (SymTerm.const 0) (t_78)
def t_80 : SymTerm := substTid (t_9) (t_79)
def t_81 : SymTerm := substTid (t_11) (t_79)
def t_82 : SymTerm := substTid (t_13) (t_79)
def t_83 : SymTerm := substTid (t_15) (t_79)
def t_84 : SymTerm := substTid (t_18) (t_79)
def t_85 : SymTerm := substTid (t_20) (t_79)
def t_86 : SymTerm := substTid (t_22) (t_79)
def t_87 : SymTerm := substTid (t_24) (t_79)
def t_88 : SymTerm := substTid (t_27) (t_79)
def t_89 : SymTerm := substTid (t_29) (t_79)
def t_90 : SymTerm := substTid (t_31) (t_79)
def t_91 : SymTerm := substTid (t_33) (t_79)
def t_92 : SymTerm := substTid (t_36) (t_79)
def t_93 : SymTerm := substTid (t_38) (t_79)
def t_94 : SymTerm := substTid (t_40) (t_79)
def t_95 : SymTerm := substTid (t_42) (t_79)
def t_96 : SymTerm := substTid (t_45) (t_79)
def t_97 : SymTerm := substTid (t_47) (t_79)
def t_98 : SymTerm := substTid (t_49) (t_79)
def t_99 : SymTerm := substTid (t_51) (t_79)
def t_100 : SymTerm := substTid (t_54) (t_79)
def t_101 : SymTerm := substTid (t_56) (t_79)
def t_102 : SymTerm := substTid (t_58) (t_79)
def t_103 : SymTerm := substTid (t_60) (t_79)
def t_104 : SymTerm := substTid (t_63) (t_79)
def t_105 : SymTerm := substTid (t_65) (t_79)
def t_106 : SymTerm := substTid (t_67) (t_79)
def t_107 : SymTerm := substTid (t_69) (t_79)
def t_108 : SymTerm := substTid (t_72) (t_79)
def t_109 : SymTerm := substTid (t_74) (t_79)
def t_110 : SymTerm := substTid (t_76) (t_79)
def t_111 : SymTerm := SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_6) (t_79)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_10) (t_80)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_12) (t_81)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_14) (t_82)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_16) (t_83)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_19) (t_84)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_21) (t_85)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_23) (t_86)) (SymTerm.const 1069066811)))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_25) (t_87)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_28) (t_88)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_30) (t_89)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_32) (t_90)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_34) (t_91)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_37) (t_92)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_39) (t_93)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_41) (t_94)) (SymTerm.const 1069066811))))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_43) (t_95)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_46) (t_96)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_48) (t_97)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_50) (t_98)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_52) (t_99)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_55) (t_100)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_57) (t_101)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_59) (t_102)) (SymTerm.const 1069066811)))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_61) (t_103)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_64) (t_104)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_66) (t_105)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_68) (t_106)) (SymTerm.const 1069066811))))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_70) (t_107)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_73) (t_108)) (SymTerm.const 1069066811)))) (SymTerm.app2 (Fn2.fbin (FBin.add) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_75) (t_109)) (SymTerm.const 1069066811))) (SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_77) (t_110)) (SymTerm.const 1069066811)))))))
def t_112 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.fsetp (Cmp.eq) true (FTy.f32) false) (t_111) (SymTerm.const 0)) (SymTerm.const 2139095040) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app1 (Fn1.fun1 (FUn.lg2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (t_111)) (SymTerm.const 1060205080) (t_79))
def t_113 : SymTerm := SymTerm.app1 (Fn1.fun1 (FUn.ex2) { rnd := none, ftz := true, sat := false, approx := true, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.mul) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (SymTerm.app2 (Fn2.fbin (FBin.sub) { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_6) (t_112)) (SymTerm.const 1069066811))
def t_114 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
def t_115 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_7) (SymTerm.const 2)
def t_116 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_114) (SymTerm.const 20) (SymTerm.const 0)) (t_115)
def t_117 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_116) (SymTerm.const 0)
def t_118 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_117) (SymTerm.const 20)) (SymTerm.const 4)) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_117) (SymTerm.const 20)) (SymTerm.const 2))
def t_119 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_118) (SymTerm.const 2)
def t_120 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_118) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_119) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_118) (SymTerm.const 2)) (SymTerm.const 12))) (t_116))
def t_121 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_120) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_118) (SymTerm.var (Var.tid))) (t_120))
def t_122 : SymTerm := SymTerm.app2 (Fn2.readOf 0 133 0) (t_118) (SymTerm.var (Var.iter 0))
def t_123 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (t_3) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_118) (SymTerm.const 3)))) (SymTerm.const 4286578688) (t_122)
def t_124 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_119) (SymTerm.var (Var.param 444 (Width.w32)))) (SymTerm.const 4286578688) (t_123)
def t_125 : SymTerm := SymTerm.app3 (Fn3.selp) (t_121) (t_124) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_116))
def t_126 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 4)
def t_127 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 2147483644))) (SymTerm.const 4)) (SymTerm.const 4)) (SymTerm.const 1)
def t_128 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.const 0) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_126) (SymTerm.const 0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t_127) (SymTerm.const 4))) (SymTerm.const 20) (t_115))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 20))
def t_129 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_128) (SymTerm.const 0)
def t_130 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_129) (SymTerm.const 20)) (SymTerm.const 4)
def t_131 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_129) (SymTerm.const 20)
def t_132 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (t_130) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_131) (SymTerm.const 2))
def t_133 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_132) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_132) (SymTerm.const 2)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_132) (SymTerm.const 2)) (SymTerm.const 12))) (t_128))
def t_134 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_132) (SymTerm.var (Var.tid))) (t_133)
def t_135 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_133) (t_134)
def t_136 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_130) (SymTerm.const 5)) (t_131)
def t_137 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_136) (SymTerm.const 31)
def t_138 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_136) (SymTerm.const 127)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_137) (SymTerm.var (Var.param 444 (Width.w32)))))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_136) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_137) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_136) (SymTerm.const 5)) (SymTerm.const 2))) (t_128))
def t_139 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_136) (SymTerm.var (Var.tid))) (t_138)
def t_140 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_138) (t_139)
def t_141 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_135) (SymTerm.app1 (Fn1.pnot) (t_140))
def t_142 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_139) (SymTerm.app1 (Fn1.pnot) (t_138))) (t_138)
def t_143 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_140) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_135)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_134) (SymTerm.app1 (Fn1.pnot) (t_133))) (t_142)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_133) (t_142))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_132) (t_136))))
def t_144 : SymTerm := SymTerm.app2 (Fn2.readOf 0 331 0) (t_136) (SymTerm.var (Var.iter 0))
def t_145 : SymTerm := SymTerm.app3 (Fn3.selp) (t_143) (t_144) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_128))
def t_146 : SymTerm := SymTerm.app3 (Fn3.selp) (t_141) (SymTerm.app2 (Fn2.readOf 0 141 0) (t_132) (SymTerm.var (Var.iter 0))) (t_145)
def t_147 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_115) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const 80))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 384 0)) (SymTerm.const 20))
def t_148 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_147) (SymTerm.const 0)
def t_149 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_148) (SymTerm.const 20)) (SymTerm.const 4)
def t_150 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_148) (SymTerm.const 20)
def t_151 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (t_149) (SymTerm.const 2)) (SymTerm.const 2)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_150) (SymTerm.const 2))
def t_152 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_151) (SymTerm.const 128)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_151) (SymTerm.const 2)) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_151) (SymTerm.const 2)) (SymTerm.const 12))) (t_147))
def t_153 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_151) (SymTerm.var (Var.tid))) (t_152)
def t_154 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_152) (t_153)
def t_155 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w32 }) (t_149) (SymTerm.const 5)) (t_150)
def t_156 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (t_155) (SymTerm.const 31)
def t_157 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (t_155) (SymTerm.const 127)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_156) (SymTerm.var (Var.param 444 (Width.w32)))))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_155) (SymTerm.const 128))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (t_156) (SymTerm.const 20) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_155) (SymTerm.const 5)) (SymTerm.const 2))) (t_147))
def t_158 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_155) (SymTerm.var (Var.tid))) (t_157)
def t_159 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (t_157) (t_158)
def t_160 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_154) (SymTerm.app1 (Fn1.pnot) (t_159))
def t_161 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_158) (SymTerm.app1 (Fn1.pnot) (t_157))) (t_157)
def t_162 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_159) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app1 (Fn1.pnot) (t_154)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_153) (SymTerm.app1 (Fn1.pnot) (t_152))) (t_161)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_152) (t_161))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (t_151) (t_155))))
def t_163 : SymTerm := SymTerm.app2 (Fn2.readOf 0 331 0) (t_155) (SymTerm.var (Var.iter 0))
def t_164 : SymTerm := SymTerm.app3 (Fn3.selp) (t_162) (t_163) (SymTerm.app1 (Fn1.initShared (Width.w32)) (t_147))
def t_165 : SymTerm := SymTerm.app3 (Fn3.selp) (t_160) (SymTerm.app2 (Fn2.readOf 0 141 0) (t_151) (SymTerm.var (Var.iter 0))) (t_164)
def t_166 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 3) (SymTerm.const 0)
def t_167 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 384 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_166)
def t_168 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_1)
def t_169 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (t_2)
def t_170 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (t_7) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (t_168) (t_169))
def t_171 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 120 (Width.w64))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 204 (Width.w32))) (t_169))) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_114) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 992))) (SymTerm.const 2)))) (SymTerm.const 2))
def t_172 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) true (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (t_168) (SymTerm.var (Var.param 204 (Width.w32))))
def t_173 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_172) (SymTerm.const 4)
def t_174 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_171) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t_173))
def t_175 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_174) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_172) (SymTerm.const 12))
def t_176 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_175) (SymTerm.const 4)
def t_177 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_176)
def t_178 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_177)
def t_179 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 2) (SymTerm.const 0)
def t_180 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 384 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_179)
def t_181 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_174) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_172) (SymTerm.const 3))
def t_182 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_181) (SymTerm.const 4)
def t_183 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_182)
def t_184 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_183)
def t_185 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 1) (SymTerm.const 0)
def t_186 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 384 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_185)
def t_187 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w64 }) (t_172) (SymTerm.const 2)
def t_188 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_174) (t_187)
def t_189 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_188) (SymTerm.const 4)
def t_190 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_189)
def t_191 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_190)
def t_192 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 0) (SymTerm.const 0)
def t_193 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 384 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_192)
def t_194 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_174) (SymTerm.const 4)
def t_195 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_194)
def t_196 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_195)
def t_197 : SymTerm := SymTerm.app2 (Fn2.carried 381 3 398) (SymTerm.var (Var.tid)) (t_127)
def t_198 : SymTerm := SymTerm.app3 (Fn3.selp) (t_126) (SymTerm.const 0) (t_197)
def t_199 : SymTerm := SymTerm.app2 (Fn2.readOf 0 430 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
def t_200 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app3 (Fn3.selp) (t_126) (t_171) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t_171) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (t_127) (t_173)))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t_187))
def t_201 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_200) (SymTerm.const 4)
def t_202 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_201)
def t_203 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_202)
def t_204 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 3)
def t_205 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w64 }) (SymTerm.app1 (Fn1.cvt false (Width.w32) true (Width.w64) (Width.w64)) (t_204)) (SymTerm.const 1)) (SymTerm.const 1)
def t_206 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_175)
def t_207 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_206)
def t_208 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_181)
def t_209 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_208)
def t_210 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_188)
def t_211 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_210)
def t_212 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_174)
def t_213 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_212)
def t_214 : SymTerm := SymTerm.app2 (Fn2.carried 381 3 399) (SymTerm.var (Var.tid)) (t_127)
def t_215 : SymTerm := SymTerm.app3 (Fn3.selp) (t_126) (SymTerm.const 0) (t_214)
def t_216 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_200)
def t_217 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_216)
def t_218 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_175) (SymTerm.const 12)
def t_219 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_218)
def t_220 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_219)
def t_221 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_181) (SymTerm.const 12)
def t_222 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_221)
def t_223 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_222)
def t_224 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_188) (SymTerm.const 12)
def t_225 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_224)
def t_226 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_225)
def t_227 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_174) (SymTerm.const 12)
def t_228 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_227)
def t_229 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_228)
def t_230 : SymTerm := SymTerm.app2 (Fn2.carried 381 3 396) (SymTerm.var (Var.tid)) (t_127)
def t_231 : SymTerm := SymTerm.app3 (Fn3.selp) (t_126) (SymTerm.const 0) (t_230)
def t_232 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_200) (SymTerm.const 12)
def t_233 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_232)
def t_234 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_233)
def t_235 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_175) (SymTerm.const 8)
def t_236 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_235)
def t_237 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_236)
def t_238 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_181) (SymTerm.const 8)
def t_239 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_238)
def t_240 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_239)
def t_241 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_188) (SymTerm.const 8)
def t_242 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_241)
def t_243 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_242)
def t_244 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_174) (SymTerm.const 8)
def t_245 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_244)
def t_246 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_245)
def t_247 : SymTerm := SymTerm.app2 (Fn2.carried 381 3 397) (SymTerm.var (Var.tid)) (t_127)
def t_248 : SymTerm := SymTerm.app3 (Fn3.selp) (t_126) (SymTerm.const 0) (t_247)
def t_249 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w64 }) (t_200) (SymTerm.const 8)
def t_250 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_249)
def t_251 : SymTerm := SymTerm.app3 (Fn3.selp) (t_170) (SymTerm.const 0) (t_250)
def t_252 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 927)) (SymTerm.const 0))
def t_253 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt false (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 464 (Width.w8)))) (SymTerm.const 0)
def t_254 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_169) (t_7)) (t_168))
def t_255 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 444 (Width.w32))) (SymTerm.const 1)
def t_256 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t_204) (SymTerm.const 0)
def t_257 : SymTerm := SymTerm.app2 (Fn2.carried 427 3 398) (SymTerm.var (Var.tid)) (t_205)
def t_258 : SymTerm := SymTerm.app3 (Fn3.selp) (t_256) (t_198) (t_257)
def t_259 : SymTerm := SymTerm.app3 (Fn3.selp) (t_255) (SymTerm.const 0) (t_258)
def t_260 : SymTerm := SymTerm.app2 (Fn2.carried 427 3 399) (SymTerm.var (Var.tid)) (t_205)
def t_261 : SymTerm := SymTerm.app3 (Fn3.selp) (t_256) (t_215) (t_260)
def t_262 : SymTerm := SymTerm.app3 (Fn3.selp) (t_255) (SymTerm.const 0) (t_261)
def t_263 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_259) (t_262)
def t_264 : SymTerm := SymTerm.app2 (Fn2.carried 427 3 396) (SymTerm.var (Var.tid)) (t_205)
def t_265 : SymTerm := SymTerm.app3 (Fn3.selp) (t_256) (t_231) (t_264)
def t_266 : SymTerm := SymTerm.app3 (Fn3.selp) (t_255) (SymTerm.const 0) (t_265)
def t_267 : SymTerm := SymTerm.app2 (Fn2.carried 427 3 397) (SymTerm.var (Var.tid)) (t_205)
def t_268 : SymTerm := SymTerm.app3 (Fn3.selp) (t_256) (t_248) (t_267)
def t_269 : SymTerm := SymTerm.app3 (Fn3.selp) (t_255) (SymTerm.const 0) (t_268)
def t_270 : SymTerm := SymTerm.app2 (Fn2.cvtPack (FTy.bf16x2)) (t_266) (t_269)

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
  { group := 0, site := 331, part := 0, depth := 0,
    indices := [],
    body := t_113,
    reads := [] }
def rd_3 : ReadDefSummary :=
  { group := 0, site := 151, part := 0, depth := 0,
    indices := [],
    body := t_125,
    reads := [] }
def rd_4 : ReadDefSummary :=
  { group := 0, site := 430, part := 0, depth := 0,
    indices := [],
    body := t_146,
    reads := [] }
def fd_0 : ReadDefSummary :=
  { group := 0, site := 384, part := 0, depth := 0,
    indices := [Var.partIndex 384 0],
    body := t_165,
    reads := [] }
def fold_0 : FoldSummary :=
  { group := 0, site := 381, reg := (3, 398), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_167) (t_178) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_180) (t_184) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_186) (t_191) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_193) (t_196) (SymTerm.app2 (Fn2.carried 381 3 398) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_127),
    reads := [
      { addr := t_176, width := Width.w32, span := 1, view := 0 },
      { addr := t_182, width := Width.w32, span := 1, view := 0 },
      { addr := t_189, width := Width.w32, span := 1, view := 0 },
      { addr := t_194, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_1 : FoldSummary :=
  { group := 0, site := 427, reg := (3, 398), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_198,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_199) (t_203) (SymTerm.app2 (Fn2.carried 427 3 398) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_205),
    reads := [
      { addr := t_201, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_2 : FoldSummary :=
  { group := 0, site := 381, reg := (3, 399), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_167) (t_207) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_180) (t_209) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_186) (t_211) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_193) (t_213) (SymTerm.app2 (Fn2.carried 381 3 399) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_127),
    reads := [
      { addr := t_175, width := Width.w32, span := 1, view := 0 },
      { addr := t_181, width := Width.w32, span := 1, view := 0 },
      { addr := t_188, width := Width.w32, span := 1, view := 0 },
      { addr := t_174, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_3 : FoldSummary :=
  { group := 0, site := 427, reg := (3, 399), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_215,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_199) (t_217) (SymTerm.app2 (Fn2.carried 427 3 399) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_205),
    reads := [
      { addr := t_200, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_4 : FoldSummary :=
  { group := 0, site := 381, reg := (3, 396), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_167) (t_220) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_180) (t_223) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_186) (t_226) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_193) (t_229) (SymTerm.app2 (Fn2.carried 381 3 396) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_127),
    reads := [
      { addr := t_218, width := Width.w32, span := 1, view := 0 },
      { addr := t_221, width := Width.w32, span := 1, view := 0 },
      { addr := t_224, width := Width.w32, span := 1, view := 0 },
      { addr := t_227, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_5 : FoldSummary :=
  { group := 0, site := 427, reg := (3, 396), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_231,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_199) (t_234) (SymTerm.app2 (Fn2.carried 427 3 396) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_205),
    reads := [
      { addr := t_232, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_6 : FoldSummary :=
  { group := 0, site := 381, reg := (3, 397), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := SymTerm.const 0,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_167) (t_237) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_180) (t_240) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_186) (t_243) (SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_193) (t_246) (SymTerm.app2 (Fn2.carried 381 3 397) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)))))),
    trips := some (t_127),
    reads := [
      { addr := t_235, width := Width.w32, span := 1, view := 0 },
      { addr := t_238, width := Width.w32, span := 1, view := 0 },
      { addr := t_241, width := Width.w32, span := 1, view := 0 },
      { addr := t_244, width := Width.w32, span := 1, view := 0 }
    ] }
def fold_7 : FoldSummary :=
  { group := 0, site := 427, reg := (3, 397), depth := 0,
    thread := SymTerm.var (Var.tid),
    init := t_248,
    update := SymTerm.app3 (Fn3.ffma { rnd := none, ftz := true, sat := false, approx := false, full := false } (FTy.f32)) (t_199) (t_251) (SymTerm.app2 (Fn2.carried 427 3 397) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))),
    trips := some (t_205),
    reads := [
      { addr := t_249, width := Width.w32, span := 1, view := 0 }
    ] }
def w_0 : WriteSummary :=
  { site := 319, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_252) (t_253),
    ptxValue := t_112,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_1 : WriteSummary :=
  { site := 311, outputView := 1, outputName := "output.softmax_lse", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t_252) (SymTerm.app1 (Fn1.pnot) (t_253))) (t_254),
    ptxValue := t_112,
    ptxReads := [],
    tolerance := some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_2 : WriteSummary :=
  { site := 471, outputView := 0, outputName := "output.o", span := 2,
    guard := t_254,
    ptxValue := t_263,
    ptxReads := [],
    tolerance := some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ)) }
def w_3 : WriteSummary :=
  { site := 471, outputView := 0, outputName := "output.o", span := 2,
    guard := t_254,
    ptxValue := t_270,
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
    familyDefs := [fd_0]
    folds := [fold_0, fold_1, fold_2, fold_3, fold_4, fold_5, fold_6, fold_7]
    writes := [w_0, w_1, w_2, w_3] }

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.Numerics
