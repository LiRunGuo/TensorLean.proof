import Reconstruct.Numerics.Core

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `prepare_varlen_num_blocks_kernel` (sm90, `107fe06823`).
- Lowered module: `Lowered.CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.sm90.flash_prepare_scheduler`
- PTX: `compiled/CUDA/flash_attention_3/src/hopper/flash_prepare_scheduler/sm90/flash_prepare_scheduler.lineinfo.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Numerics

def t_0 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 991)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)) (SymTerm.var (Var.tid))) (SymTerm.var (Var.param 64 (Width.w32)))))
def t_1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
def t_2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 153 (Width.w8)))) (SymTerm.const 0)) (SymTerm.app2 (Fn2.cutValue 261 (Width.w32)) (t_1) (SymTerm.var (Var.tid))) (SymTerm.app2 (Fn2.cutValue 270 (Width.w32)) (t_1) (SymTerm.var (Var.tid)))) (SymTerm.const 1)

def w_0 : WriteSummary :=
  { site := 43, outputView := 4, outputName := "output 4", span := 1,
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.const 0))),
    ptxValue := SymTerm.const 0,
    ptxReads := [],
    tolerance := none }
def w_1 : WriteSummary :=
  { site := 300, outputView := 3, outputName := "output 3", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_0) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.const 0))),
    ptxValue := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_2) (SymTerm.const 4)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 16) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_2) (SymTerm.const 3)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 8) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_2) (SymTerm.const 2)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 4) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_2) (SymTerm.const 1)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 1) (SymTerm.const 2))))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 154 (Width.w8)))) (SymTerm.const 0)) (SymTerm.var (Var.param 72 (Width.w32))) (SymTerm.const 1))) (SymTerm.var (Var.param 68 (Width.w32))),
    ptxReads := [],
    tolerance := none }
def w_2 : WriteSummary :=
  { site := 303, outputView := 1, outputName := "output 1", span := 1,
    guard := t_0,
    ptxValue := SymTerm.app2 (Fn2.cutValue 260 (Width.w32)) (t_1) (SymTerm.var (Var.tid)),
    ptxReads := [],
    tolerance := none }
def w_3 : WriteSummary :=
  { site := 305, outputView := 0, outputName := "output 0", span := 1,
    guard := t_0,
    ptxValue := SymTerm.app2 (Fn2.cutValue 259 (Width.w32)) (t_1) (SymTerm.var (Var.tid)),
    ptxReads := [],
    tolerance := none }
def w_4 : WriteSummary :=
  { site := 307, outputView := 2, outputName := "output 2", span := 1,
    guard := t_0,
    ptxValue := SymTerm.app2 (Fn2.cutValue 258 (Width.w32)) (t_1) (SymTerm.var (Var.tid)),
    ptxReads := [],
    tolerance := none }

set_option maxRecDepth 200000 in
def summary : KernelNumericsSummary :=
  { ntid := 1024
    inputViews := [

  ]
    inputRanges := []
    floatParams := []
    intParams := []
    sregRanges := [
    (SReg.nctaidX, 1, 2147483647),
    (SReg.ctaidX, 0, 2147483646),
    (SReg.nctaidY, 1, 1),
    (SReg.ctaidY, 0, 0),
    (SReg.nctaidZ, 1, 1),
    (SReg.ctaidZ, 0, 0)
  ]
    readDefs := []
    familyDefs := []
    folds := []
    writes := [w_0, w_1, w_2, w_3, w_4] }

end FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Numerics
