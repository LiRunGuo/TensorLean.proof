import Reconstruct.Numerics.Core

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `prepare_varlen_num_blocks_kernel` (sm90, `8c72912589`).
- Lowered module: `Lowered.CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.sm90.flash_prepare_scheduler`
- PTX: `compiled/CUDA/flash_attention_3/src/hopper/flash_prepare_scheduler/sm90/flash_prepare_scheduler.lineinfo.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».Numerics

def t_0 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 31)
def t_1 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (t_0) (SymTerm.const 31)) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5)) (SymTerm.const 31) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 992)))) (SymTerm.var (Var.param 64 (Width.w32))))
def t_2 : SymTerm := SymTerm.app1 (Fn1.pnot) (t_1)
def t_3 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.nctaidX))) (SymTerm.const 1)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 80 (Width.w32))) (SymTerm.const 1))
def t_4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidZ))) (SymTerm.const 140737488355328)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 2147483648)) (SymTerm.var (Var.sreg (SReg.ctaidX))))
def t_5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.max) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (t_3) (SymTerm.app3 (Fn3.selp) (t_1) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 140 (Width.w32)) (t_4) (SymTerm.var (Var.tid)))) (SymTerm.app2 (Fn2.cutValue 185 (Width.w32)) (t_4) (SymTerm.var (Var.tid)))) (SymTerm.const 1)

def w_0 : WriteSummary :=
  { site := 41, outputView := 4, outputName := "output 4", span := 1,
    guard := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.pbin (PBin.or)) (SymTerm.app2 (Fn2.setp (Cmp.ne) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 112 (Width.w64))) (SymTerm.const 0))),
    ptxValue := SymTerm.const 0,
    ptxReads := [],
    tolerance := none }
def w_1 : WriteSummary :=
  { site := 212, outputView := 3, outputName := "output 3", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_2) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 144 (Width.w64))) (SymTerm.const 0))),
    ptxValue := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w32 }) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_5) (SymTerm.const 4)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 16) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_5) (SymTerm.const 3)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 8) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.le) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_5) (SymTerm.const 2)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 4) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.gt) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_5) (SymTerm.const 1)) (SymTerm.var (Var.param 156 (Width.w32)))) (SymTerm.const 1) (SymTerm.const 2))))) (SymTerm.app3 (Fn3.selp) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w16 }) (SymTerm.app1 (Fn1.cvt true (Width.w8) false (Width.w16) (Width.w16)) (SymTerm.var (Var.param 154 (Width.w8)))) (SymTerm.const 0)) (SymTerm.var (Var.param 72 (Width.w32))) (SymTerm.const 1))) (SymTerm.var (Var.param 68 (Width.w32))),
    ptxReads := [],
    tolerance := none }
def w_2 : WriteSummary :=
  { site := 216, outputView := 0, outputName := "output 0", span := 1,
    guard := t_2,
    ptxValue := SymTerm.app3 (Fn3.selp) (t_3) (SymTerm.const 1) (SymTerm.app2 (Fn2.cutValue 183 (Width.w32)) (t_4) (SymTerm.var (Var.tid))),
    ptxReads := [],
    tolerance := none }
def w_3 : WriteSummary :=
  { site := 219, outputView := 1, outputName := "output 1", span := 1,
    guard := t_2,
    ptxValue := SymTerm.app3 (Fn3.selp) (t_1) (SymTerm.const 0) (SymTerm.app2 (Fn2.cutValue 85 (Width.w32)) (t_4) (SymTerm.var (Var.tid))),
    ptxReads := [],
    tolerance := none }

set_option maxRecDepth 200000 in
def summary : KernelNumericsSummary :=
  { ntid := 512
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
    writes := [w_0, w_1, w_2, w_3] }

end FA_3.prepare_varlen_num_blocks_kernel.«8c72912589».Numerics
