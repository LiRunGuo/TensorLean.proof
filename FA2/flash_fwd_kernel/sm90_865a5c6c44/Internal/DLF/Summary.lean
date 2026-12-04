import Lowered.CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_hdim128_bf16_sm80.sm90.flash_fwd_hdim128_bf16_sm80
import Reconstruct.DlfDrf.Summary

/-! Static, zero-`Check`, zero-`HB`, zero-SMT Deadlock-Freedom synchronization summary
emitted offline from symbolic execution (`ProofCore`-only). -/

set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec.Numerics
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf

namespace FA_2.flash_fwd_kernel.«865a5c6c44».DLF

def ptx : String :=
  include_str "../../kernel.ptx"

private def t0 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 180 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 7)))
private def t1 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 0) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t2 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 1) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t3 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 2) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t4 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 3) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t5 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 4) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t6 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 5) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t7 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 6) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t8 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 7) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t9 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 8) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t10 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 9) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t11 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 10) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t12 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 11) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t13 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 12) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t14 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 13) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t15 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 14) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t16 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 15) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t17 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 16) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t18 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 17) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t19 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 18) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t20 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 19) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t21 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 20) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t22 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 21) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t23 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 22) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t24 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 23) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t25 : SymTerm := SymTerm.app2 (Fn2.mulWide { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 4)
private def t26 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 240 (Width.w64))) (t25)))
private def t27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 184 (Width.w32))) (t26)) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 264 (Width.w64))) (SymTerm.const 0)) (SymTerm.const 0) (SymTerm.var (Var.param 188 (Width.w32))))
private def t28 : SymTerm := SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (SymTerm.const 0)) (t27) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.initCell (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 248 (Width.w64))) (t25))) (t26))
private def t29 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t0) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w32 }) (t28) (SymTerm.const 33)))
private def t30 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 24) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t31 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 25) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t32 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 26) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t33 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.const 27) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t34 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t28) (SymTerm.const 31)
private def t35 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.s, width := Width.w32 }) (t34) (SymTerm.const 31)) (SymTerm.const 27))) (SymTerm.const 5)) (SymTerm.const 4294967294)
private def t36 : SymTerm := SymTerm.app1 (Fn1.cvt true (Width.w32) false (Width.w64) (Width.w64)) (t35)
private def t37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (t36)
private def t38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t37) (SymTerm.const 1)
private def t39 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (SymTerm.app2 (Fn2.zcmp (Cmp.eq)) (SymTerm.var (Var.iter 0)) (SymTerm.const 0))
private def t40 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1))) (SymTerm.const (-1)))) (SymTerm.const 0))
private def t41 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.zcmp (Cmp.le)) (SymTerm.const 1) (SymTerm.var (Var.iter 0))) (t40)
private def t42 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.sub) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 1)) (SymTerm.const 36)
private def t43 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t0) (t0)
private def t44 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t43) (SymTerm.var (Var.iter 0))) (SymTerm.var (Var.iter 0))
private def t45 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.var (Var.iter 0)) (SymTerm.const 36)
private def t46 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 28)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t47 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 29)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t48 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 30)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t49 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 31)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t50 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t35) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.iter 0)) (SymTerm.const (-1)))) (SymTerm.const 0))
private def t51 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t52 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t53 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))
private def t54 : SymTerm := SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t45) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid))

def summary : DlfSummary :=
  { ntid := 128
    params := [(240, Width.w64), (248, Width.w64), (180, Width.w32), (0, Width.w64), (24, Width.w64), (72, Width.w64), (48, Width.w64), (8, Width.w64), (56, Width.w64), (32, Width.w64), (80, Width.w64), (104, Width.w32), (184, Width.w32), (264, Width.w64), (188, Width.w32), (16, Width.w64), (64, Width.w64), (40, Width.w64), (88, Width.w64), (160, Width.w64), (465, Width.w8), (464, Width.w8), (212, Width.w32), (176, Width.w32), (96, Width.w32), (112, Width.w64), (128, Width.w64), (144, Width.w64), (136, Width.w64), (224, Width.w64), (232, Width.w64)]
    groups := [
    { threads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
      items := [
        .op 132 129 (t0) (SyncOpSym.cpIssue (t1) (t1)) (SymTerm.const 0),
        .op 135 132 (t0) (SyncOpSym.cpIssue (t2) (t2)) (SymTerm.const 0),
        .op 139 136 (t0) (SyncOpSym.cpIssue (t3) (t3)) (SymTerm.const 0),
        .op 142 139 (t0) (SyncOpSym.cpIssue (t4) (t4)) (SymTerm.const 0),
        .op 145 142 (t0) (SyncOpSym.cpIssue (t5) (t5)) (SymTerm.const 0),
        .op 149 146 (t0) (SyncOpSym.cpIssue (t6) (t6)) (SymTerm.const 0),
        .op 152 149 (t0) (SyncOpSym.cpIssue (t7) (t7)) (SymTerm.const 0),
        .op 155 152 (t0) (SyncOpSym.cpIssue (t8) (t8)) (SymTerm.const 0),
        .op 158 155 (t0) (SyncOpSym.cpIssue (t9) (t9)) (SymTerm.const 0),
        .op 161 158 (t0) (SyncOpSym.cpIssue (t10) (t10)) (SymTerm.const 0),
        .op 164 161 (t0) (SyncOpSym.cpIssue (t11) (t11)) (SymTerm.const 0),
        .op 167 164 (t0) (SyncOpSym.cpIssue (t12) (t12)) (SymTerm.const 0),
        .op 170 167 (t0) (SyncOpSym.cpIssue (t13) (t13)) (SymTerm.const 0),
        .op 173 170 (t0) (SyncOpSym.cpIssue (t14) (t14)) (SymTerm.const 0),
        .op 176 173 (t0) (SyncOpSym.cpIssue (t15) (t15)) (SymTerm.const 0),
        .op 179 176 (t0) (SyncOpSym.cpIssue (t16) (t16)) (SymTerm.const 0),
        .op 211 208 (t0) (SyncOpSym.cpIssue (t17) (t17)) (SymTerm.const 0),
        .op 214 211 (t0) (SyncOpSym.cpIssue (t18) (t18)) (SymTerm.const 0),
        .op 217 214 (t0) (SyncOpSym.cpIssue (t19) (t19)) (SymTerm.const 0),
        .op 220 217 (t0) (SyncOpSym.cpIssue (t20) (t20)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t1)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t2)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t3)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t4)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t5)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t6)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t7)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t8)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t9)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t10)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t11)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t12)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t13)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t14)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t15)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t16)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t17)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t18)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t19)) (SymTerm.const 0),
        .op 222 219 (t0) (SyncOpSym.cpWait (t20)) (SymTerm.const 0),
        .op 223 10000 (t0) (SyncOpSym.barSync 0 (none)) (SymTerm.const 0),
        .op 230 10227 (t0) (SyncOpSym.cpIssue (t21) (t21)) (SymTerm.const 0),
        .op 233 10230 (t0) (SyncOpSym.cpIssue (t22) (t22)) (SymTerm.const 0),
        .op 237 10234 (t0) (SyncOpSym.cpIssue (t23) (t23)) (SymTerm.const 0),
        .op 240 10237 (t0) (SyncOpSym.cpIssue (t24) (t24)) (SymTerm.const 0),
        .op 377 10374 (t0) (SyncOpSym.cpWait (t21)) (SymTerm.const 0),
        .op 377 10374 (t0) (SyncOpSym.cpWait (t22)) (SymTerm.const 0),
        .op 377 10374 (t0) (SyncOpSym.cpWait (t23)) (SymTerm.const 0),
        .op 377 10374 (t0) (SyncOpSym.cpWait (t24)) (SymTerm.const 0),
        .op 378 20000 (t0) (SyncOpSym.barSync 0 (none)) (t0),
        .op 387 20383 (t29) (SyncOpSym.cpIssue (t30) (t30)) (SymTerm.const 0),
        .op 389 20385 (t29) (SyncOpSym.cpIssue (t31) (t31)) (SymTerm.const 0),
        .op 392 20388 (t29) (SyncOpSym.cpIssue (t32) (t32)) (SymTerm.const 0),
        .op 394 20390 (t29) (SyncOpSym.cpIssue (t33) (t33)) (SymTerm.const 0),
        .op 429 30000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 434 40000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 438 50000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 442 60000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 446 70000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 450 80000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 454 90000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 458 100000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .loop 0 717 110000 (t29) (t38) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (t36) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w64 }) (SymTerm.const (-1)) (t37))) (SymTerm.const (-2147483648))) [
          .op 720 715 (t39) (SyncOpSym.cpWait (t30)) (SymTerm.const 0),
          .op 720 715 (t39) (SyncOpSym.cpWait (t31)) (SymTerm.const 0),
          .op 720 715 (t39) (SyncOpSym.cpWait (t32)) (SymTerm.const 0),
          .op 720 715 (t39) (SyncOpSym.cpWait (t33)) (SymTerm.const 0),
          .op 720 715 (t41) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (SymTerm.const 32)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 720 715 (t41) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (SymTerm.const 33)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 720 715 (t41) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (SymTerm.const 34)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 720 715 (t41) (SyncOpSym.cpWait (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.mul) (ZTy.int)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t42) (SymTerm.const 35)) (SymTerm.const 1024)) (SymTerm.var (Var.tid)))) (SymTerm.const 0),
          .op 721 10000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (t44),
          .op 728 10723 (t29) (SyncOpSym.cpIssue (t46) (t46)) (SymTerm.const 0),
          .op 730 10725 (t29) (SyncOpSym.cpIssue (t47) (t47)) (SymTerm.const 0),
          .op 732 10727 (t29) (SyncOpSym.cpIssue (t48) (t48)) (SymTerm.const 0),
          .op 734 10729 (t29) (SyncOpSym.cpIssue (t49) (t49)) (SymTerm.const 0),
          .op 833 10828 (t29) (SyncOpSym.cpWait (t46)) (SymTerm.const 0),
          .op 833 10828 (t29) (SyncOpSym.cpWait (t47)) (SymTerm.const 0),
          .op 833 10828 (t29) (SyncOpSym.cpWait (t48)) (SymTerm.const 0),
          .op 833 10828 (t29) (SyncOpSym.cpWait (t49)) (SymTerm.const 0),
          .op 834 20000 (SymTerm.const 1) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t44) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (t29) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w64 }) (SymTerm.const 0) (SymTerm.var (Var.iter 0)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.iter 0)) (t38)))),
          .op 845 20838 (t50) (SyncOpSym.cpIssue (t51) (t51)) (SymTerm.const 0),
          .op 847 20840 (t50) (SyncOpSym.cpIssue (t52) (t52)) (SymTerm.const 0),
          .op 849 20842 (t50) (SyncOpSym.cpIssue (t53) (t53)) (SymTerm.const 0),
          .op 851 20844 (t50) (SyncOpSym.cpIssue (t54) (t54)) (SymTerm.const 0),
          .op 893 30000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 898 40000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 902 50000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 906 60000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 910 70000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 914 80000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 918 90000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
          .op 922 100000 (SymTerm.const 1) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0)
        ],
        .op 1313 120000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1317 130000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1321 140000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1325 150000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1329 160000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1333 170000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1337 180000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1341 190000 (t0) (SyncOpSym.warpCollective 1 4294967295) (SymTerm.const 0),
        .op 1722 200000 (t0) (SyncOpSym.barSync 0 (none)) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t43) (SymTerm.app3 (Fn3.selp) (t29) (SymTerm.app2 (Fn2.zbin (ZBin.add) (ZTy.int)) (t38) (t38)) (SymTerm.const 0)))
      ] }
  ]
    objects := []
    cutLines := []
    cutFacts := []
    hasDynamicObjects := true }

end FA_2.flash_fwd_kernel.«865a5c6c44».DLF
