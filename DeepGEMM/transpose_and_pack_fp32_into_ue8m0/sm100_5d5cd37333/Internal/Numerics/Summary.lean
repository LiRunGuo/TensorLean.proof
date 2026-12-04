import Reconstruct.Numerics.FwdShift

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `transpose_and_pack_fp32_into_ue8m0` (sm100, `sm100_5d5cd37333`).
- Lowered module: `Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_and_pack_fp32_into_ue8m0.sm100.transpose_and_pack_fp32_into_ue8m0`
- PTX: `compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/smxx_layout/transpose_and_pack_fp32_into_ue8m0/sm100/transpose_and_pack_fp32_into_ue8m0.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace DeepGEMM.transpose_and_pack_fp32_into_ue8m0.sm100_5d5cd37333.Numerics
set_option maxRecDepth 200000
set_option linter.all false

private abbrev _u32 : ITy := ITy.mk Basic.u Width.w32
private abbrev _s32 : ITy := ITy.mk Basic.s Width.w32
private abbrev _u64 : ITy := ITy.mk Basic.u Width.w64
private abbrev _s64 : ITy := ITy.mk Basic.s Width.w64
private abbrev _m0 : FMods := FMods.mk none false false false false
noncomputable def exactF1 : List Fn1 := [Fn1.pnot, Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16), Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)]
noncomputable def exactF2 : List Fn2 := [Fn2.mulWide _u32, Fn2.shl { basic := Basic.b, width := Width.w64 }, Fn2.ibin (IBin.add) _s64, Fn2.ibin (IBin.mulLo) _u64, Fn2.setp (Cmp.gt) _u32, Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w16 }, Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }, Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }, Fn2.setp (Cmp.ge) _u32, Fn2.pbin (PBin.and)]
noncomputable def exactF3 : List Fn3 := [Fn3.madLo _s32]
noncomputable def exactV  : List Var := [Var.param 0 (Width.w64), Var.sreg (SReg.ctaidY), Var.param 16 (Width.w32), Var.sreg (SReg.ctaidX), Var.tid, Var.partIndex 28 0]
noncomputable def exactC  : List ℤ   := [7, 6144, 16, 4, 383, 48, 1366]
noncomputable def exactDagBlob : String := "1,0;1,1;1,2;4,0,1,2;0,0;4,1,3,4;1,3;0,1;4,0,6,7;4,2,5,8;4,2,0,9;1,4;0,2;4,0,11,12;4,2,10,13;1,5;0,3;4,3,15,16;4,2,14,17;0,4;4,4,11,19;3,0,20;0,5;3,1,11;0,6;4,5,23,24;4,6,25,22;4,7,23,26;3,2,27;5,0,6,22,28;4,8,29,2;3,0,30;4,9,21,31"
noncomputable def exactDag : Array SymTerm := decodeExactDag exactF1 exactF2 exactF3 exactV exactC exactDagBlob

noncomputable def t_0 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.var (Var.tid))
noncomputable def t_1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.mulHi) { basic := Basic.u, width := Width.w16 }) (t_0) (SymTerm.const 1366)
noncomputable def t_2 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t_0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t_1) (SymTerm.const 48))
noncomputable def t_3 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w16 }) (t_2) (SymTerm.const 32)) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w16 }) (t_1) (SymTerm.const 2)))) (SymTerm.const 2)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 54 0)) (SymTerm.const 4))))
noncomputable def t_4 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 4)) (SymTerm.const 1)) (SymTerm.const 0)) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 5)) (SymTerm.const 1)) (SymTerm.const 1))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 6)) (SymTerm.const 1)) (SymTerm.const 2))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 7)) (SymTerm.const 1)) (SymTerm.const 3))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 8)) (SymTerm.const 1)) (SymTerm.const 4))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 9)) (SymTerm.const 1)) (SymTerm.const 5))
noncomputable def t_5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (t_4) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 10)) (SymTerm.const 1)) (SymTerm.const 6))
noncomputable def t_6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.xor) { basic := Basic.u, width := Width.w64 }) (t_5) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 11)) (SymTerm.const 1)) (SymTerm.const 7))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 12)) (SymTerm.const 1)) (SymTerm.const 8))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 2)) (SymTerm.const 1)) (SymTerm.const 9))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_3) (SymTerm.const 3)) (SymTerm.const 1)) (SymTerm.const 10))
noncomputable def t_7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t_6) (SymTerm.const 511)
noncomputable def t_8 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_6) (SymTerm.const 9)
noncomputable def t_9 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app2 (Fn2.pbin (PBin.and)) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t_7) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 4294967248) (SymTerm.var (Var.param 16 (Width.w32)))) (SymTerm.const 48)) (SymTerm.const 3)))) (SymTerm.app2 (Fn2.setp (Cmp.lt) { basic := Basic.u, width := Width.w64 }) (t_6) (SymTerm.const 2048))) (SymTerm.app2 (Fn2.setp (Cmp.eq) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_6) (SymTerm.const 511)) (SymTerm.const 16)) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }) (t_8) (SymTerm.const 3)) (SymTerm.const 4))) (t_3))
noncomputable def t_10 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t_8) (SymTerm.const 3)) (SymTerm.const 0)
noncomputable def t_11 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 33 0) (t_7) (SymTerm.var (Var.iter 0)) (t_10)
noncomputable def t_12 : SymTerm := SymTerm.app1 (Fn1.initShared (Width.w32)) (t_3)
noncomputable def t_13 : SymTerm := SymTerm.app3 (Fn3.selp) (t_9) (t_11) (t_12)
noncomputable def t_14 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) ((dagTerm exactDag 18))
noncomputable def t_15 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 48) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t_2))) (SymTerm.var (Var.param 16 (Width.w32)))
noncomputable def t_16 : SymTerm := SymTerm.app3 (Fn3.selp) (t_15) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 54 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 1) (SymTerm.const 0)))
noncomputable def t_17 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_16) (SymTerm.const 15)
noncomputable def t_18 : SymTerm := SymTerm.app3 (Fn3.selp) (t_15) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 54 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 0) (SymTerm.const 0)))
noncomputable def t_19 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_18) (SymTerm.const 23)
noncomputable def t_20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_17) (t_19)
noncomputable def t_21 : SymTerm := SymTerm.app3 (Fn3.selp) (t_15) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 54 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 2) (SymTerm.const 0)))
noncomputable def t_22 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_21) (SymTerm.const 7)
noncomputable def t_23 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_20) (t_22)
noncomputable def t_24 : SymTerm := SymTerm.app3 (Fn3.selp) (t_15) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 54 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 3) (SymTerm.const 0)))
noncomputable def t_25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w32 }) (t_24) (t_24)
noncomputable def t_26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_23) (t_25)

noncomputable def fd_0 : ReadDefSummary :=
  { group := 0, site := 54, part := 0, depth := 0,
    indices := [Var.partIndex 54 0],
    body := t_13,
    reads := [] }
noncomputable def fd_1 : ReadDefSummary :=
  { group := 0, site := 33, part := 0, depth := 0,
    indices := [Var.partIndex 33 0],
    body := SymTerm.app3 (Fn3.familyReadOf 0 28 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 33 0)) (SymTerm.const 1)) (SymTerm.const 0)),
    reads := [] }
noncomputable def fd_2 : ReadDefSummary :=
  { group := 0, site := 28, part := 0, depth := 0,
    indices := [Var.partIndex 28 0],
    body := t_14,
    reads := [
      { addr := (dagTerm exactDag 18), width := Width.w32, span := 1, view := 0 }
    ] }
noncomputable def w_0 : WriteSummary :=
  { site := 104, outputView := 0, outputName := "output 0", span := 1,
    guard := (dagTerm exactDag 32),
    ptxValue := t_26,
    ptxReads := [],
    tolerance := none }

set_option maxRecDepth 200000 in
noncomputable def summary : KernelNumericsSummary :=
  { ntid := 512
    inputViews := [
    { position := 0, name := "input.sf", fmt := some .fp32, intInfo := none }
  ]
    inputRanges := [
    ("input.sf", { lo := ({ num := 1, den := 85070591730234615865843651857942052864, den_nz := by decide, reduced := by decide } : ℚ), hi := 170141183460469231731687303715884105728, negInf := false })
  ]
    floatParams := []
    intParams := []
    sregRanges := [
    (SReg.nctaidX, 1, 89478486),
    (SReg.ctaidX, 0, 89478485),
    (SReg.nctaidZ, 1, 1),
    (SReg.ctaidZ, 0, 0)
  ]
    readDefs := []
    familyDefs := [fd_0, fd_1, fd_2]
    folds := []
    writes := [w_0] }

end DeepGEMM.transpose_and_pack_fp32_into_ue8m0.sm100_5d5cd37333.Numerics
