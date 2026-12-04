import Reconstruct.Numerics.FwdShift

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `pack_fp32_into_ue8m0` (sm90, `572964f7c0`).
- Lowered module: `Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.pack_fp32_into_ue8m0.sm90.pack_fp32_into_ue8m0`
- PTX: `compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/smxx_layout/pack_fp32_into_ue8m0/sm90/pack_fp32_into_ue8m0.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Numerics
set_option maxRecDepth 200000
set_option linter.all false

private abbrev _u32 : ITy := ITy.mk Basic.u Width.w32
private abbrev _s32 : ITy := ITy.mk Basic.s Width.w32
private abbrev _u64 : ITy := ITy.mk Basic.u Width.w64
private abbrev _s64 : ITy := ITy.mk Basic.s Width.w64
private abbrev _m0 : FMods := FMods.mk none false false false false
noncomputable def exactF1 : List Fn1 := [Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64), Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32), Fn1.pnot]
noncomputable def exactF2 : List Fn2 := [Fn2.mulWide _u32, Fn2.shr _u32, Fn2.ibin (IBin.add) _s64, Fn2.shl { basic := Basic.b, width := Width.w32 }, Fn2.ibin (IBin.mulLo) _s32, Fn2.ibin (IBin.add) _s32, Fn2.shl { basic := Basic.b, width := Width.w64 }, Fn2.ibin (IBin.rem) _u32, Fn2.ibin (IBin.mulLo) _s64, Fn2.ibin (IBin.mulLo) _u64, Fn2.ibin (IBin.sub) _s32, Fn2.ibin (IBin.min) _u32, Fn2.setp (Cmp.ge) _u32, Fn2.pbin (PBin.and)]
noncomputable def exactF3 : List Fn3 := []
noncomputable def exactV  : List Var := [Var.param 0 (Width.w64), Var.sreg (SReg.ctaidY), Var.tid, Var.param 24 (Width.w32), Var.sreg (SReg.ctaidX), Var.iter 0, Var.partIndex 90 0, Var.partIndex 66 0, Var.partIndex 114 0, Var.partIndex 138 0, Var.param 32 (Width.w32)]
noncomputable def exactC  : List ℤ   := [16, 5, 2, 7, 32, 512, 4, 128]
noncomputable def exactDagBlob : String := "1,0;1,1;0,0;4,0,1,2;1,2;0,1;4,1,4,5;3,0,6;4,2,3,7;3,1,8;0,2;4,3,9,10;1,3;4,4,11,12;4,5,13,12;3,0,14;1,4;0,3;4,3,16,17;3,0,18;4,2,15,19;4,6,20,10;4,2,0,21;0,4;4,7,4,23;4,0,24,2;1,5;0,5;4,8,26,27;4,2,25,28;4,2,22,29;1,6;0,6;4,9,31,32;4,2,30,33;3,0,13;4,2,35,19;4,6,36,10;4,2,0,37;4,2,38,29;1,7;4,9,40,32;4,2,39,41;4,5,14,12;3,0,43;4,2,44,19;4,6,45,10;4,2,0,46;4,2,47,29;1,8;4,9,49,32;4,2,48,50;4,5,43,12;3,0,52;4,2,53,19;4,6,54,10;4,2,0,55;4,2,56,29;1,9;4,9,58,32;4,2,57,59;1,10;4,3,1,32;4,10,61,62;4,11,63,2;4,12,6,64;3,2,65;4,10,12,18;0,7;4,11,67,68;4,1,69,10;4,12,24,70;3,2,71;4,13,66,72"
noncomputable def exactDag : Array SymTerm := decodeExactDag exactF1 exactF2 exactF3 exactV exactC exactDagBlob

noncomputable def t_0 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) ((dagTerm exactDag 34))
noncomputable def t_1 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) ((dagTerm exactDag 42))
noncomputable def t_2 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) ((dagTerm exactDag 51))
noncomputable def t_3 : SymTerm := SymTerm.app1 (Fn1.initCell (Width.w32)) ((dagTerm exactDag 60))
noncomputable def t_4 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 16)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 5))))) (SymTerm.const 2)
noncomputable def t_5 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_4) (SymTerm.const 1)) (SymTerm.var (Var.param 28 (Width.w32)))
noncomputable def t_6 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 0) (SymTerm.const 0)
noncomputable def t_7 : SymTerm := SymTerm.app3 (Fn3.selp) (t_5) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6))
noncomputable def t_8 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_7) (SymTerm.const 15)
noncomputable def t_9 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t_4) (SymTerm.var (Var.param 28 (Width.w32)))
noncomputable def t_10 : SymTerm := SymTerm.app3 (Fn3.selp) (t_9) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6))
noncomputable def t_11 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_10) (SymTerm.const 23)
noncomputable def t_12 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_8) (t_11)
noncomputable def t_13 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_4) (SymTerm.const 2)) (SymTerm.var (Var.param 28 (Width.w32)))
noncomputable def t_14 : SymTerm := SymTerm.app3 (Fn3.selp) (t_13) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6))
noncomputable def t_15 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_14) (SymTerm.const 7)
noncomputable def t_16 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_12) (t_15)
noncomputable def t_17 : SymTerm := SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_4) (SymTerm.const 3)) (SymTerm.var (Var.param 28 (Width.w32)))
noncomputable def t_18 : SymTerm := SymTerm.app3 (Fn3.selp) (t_17) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6))
noncomputable def t_19 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_18) (SymTerm.const 1)
noncomputable def t_20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_16) (t_19)
noncomputable def t_21 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 1) (SymTerm.const 0)
noncomputable def t_22 : SymTerm := SymTerm.app3 (Fn3.selp) (t_5) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21))
noncomputable def t_23 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_22) (SymTerm.const 15)
noncomputable def t_24 : SymTerm := SymTerm.app3 (Fn3.selp) (t_9) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21))
noncomputable def t_25 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_24) (SymTerm.const 23)
noncomputable def t_26 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_23) (t_25)
noncomputable def t_27 : SymTerm := SymTerm.app3 (Fn3.selp) (t_13) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21))
noncomputable def t_28 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_27) (SymTerm.const 7)
noncomputable def t_29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_26) (t_28)
noncomputable def t_30 : SymTerm := SymTerm.app3 (Fn3.selp) (t_17) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21))
noncomputable def t_31 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_30) (SymTerm.const 1)
noncomputable def t_32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_29) (t_31)
noncomputable def t_33 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 2) (SymTerm.const 0)
noncomputable def t_34 : SymTerm := SymTerm.app3 (Fn3.selp) (t_5) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33))
noncomputable def t_35 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_34) (SymTerm.const 15)
noncomputable def t_36 : SymTerm := SymTerm.app3 (Fn3.selp) (t_9) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33))
noncomputable def t_37 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_36) (SymTerm.const 23)
noncomputable def t_38 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_35) (t_37)
noncomputable def t_39 : SymTerm := SymTerm.app3 (Fn3.selp) (t_13) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33))
noncomputable def t_40 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_39) (SymTerm.const 7)
noncomputable def t_41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_38) (t_40)
noncomputable def t_42 : SymTerm := SymTerm.app3 (Fn3.selp) (t_17) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33))
noncomputable def t_43 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_42) (SymTerm.const 1)
noncomputable def t_44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_41) (t_43)
noncomputable def t_45 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.const 3) (SymTerm.const 0)
noncomputable def t_46 : SymTerm := SymTerm.app3 (Fn3.selp) (t_5) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45))
noncomputable def t_47 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_46) (SymTerm.const 15)
noncomputable def t_48 : SymTerm := SymTerm.app3 (Fn3.selp) (t_9) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45))
noncomputable def t_49 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_48) (SymTerm.const 23)
noncomputable def t_50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_47) (t_49)
noncomputable def t_51 : SymTerm := SymTerm.app3 (Fn3.selp) (t_13) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45))
noncomputable def t_52 : SymTerm := SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w32 }) (t_51) (SymTerm.const 7)
noncomputable def t_53 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_50) (t_52)
noncomputable def t_54 : SymTerm := SymTerm.app3 (Fn3.selp) (t_17) (SymTerm.const 0) (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45))
noncomputable def t_55 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_54) (SymTerm.const 1)
noncomputable def t_56 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (t_53) (t_55)

noncomputable def fd_0 : ReadDefSummary :=
  { group := 0, site := 90, part := 0, depth := 0,
    indices := [Var.partIndex 90 0],
    body := t_0,
    reads := [
      { addr := (dagTerm exactDag 34), width := Width.w32, span := 1, view := 0 }
    ] }
noncomputable def fd_1 : ReadDefSummary :=
  { group := 0, site := 66, part := 0, depth := 0,
    indices := [Var.partIndex 66 0],
    body := t_1,
    reads := [
      { addr := (dagTerm exactDag 42), width := Width.w32, span := 1, view := 0 }
    ] }
noncomputable def fd_2 : ReadDefSummary :=
  { group := 0, site := 114, part := 0, depth := 0,
    indices := [Var.partIndex 114 0],
    body := t_2,
    reads := [
      { addr := (dagTerm exactDag 51), width := Width.w32, span := 1, view := 0 }
    ] }
noncomputable def fd_3 : ReadDefSummary :=
  { group := 0, site := 138, part := 0, depth := 0,
    indices := [Var.partIndex 138 0],
    body := t_3,
    reads := [
      { addr := (dagTerm exactDag 60), width := Width.w32, span := 1, view := 0 }
    ] }
noncomputable def w_0 : WriteSummary :=
  { site := 184, outputView := 0, outputName := "output 0", span := 1,
    guard := (dagTerm exactDag 73),
    ptxValue := t_20,
    ptxReads := [],
    tolerance := none }
noncomputable def w_1 : WriteSummary :=
  { site := 184, outputView := 0, outputName := "output 0", span := 1,
    guard := (dagTerm exactDag 73),
    ptxValue := t_32,
    ptxReads := [],
    tolerance := none }
noncomputable def w_2 : WriteSummary :=
  { site := 184, outputView := 0, outputName := "output 0", span := 1,
    guard := (dagTerm exactDag 73),
    ptxValue := t_44,
    ptxReads := [],
    tolerance := none }
noncomputable def w_3 : WriteSummary :=
  { site := 184, outputView := 0, outputName := "output 0", span := 1,
    guard := (dagTerm exactDag 73),
    ptxValue := t_56,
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
    intParams := [
    (32, Width.w32, 0, 1073741824)
  ]
    sregRanges := [
    (SReg.nctaidX, 1, 33554432),
    (SReg.ctaidX, 0, 33554431),
    (SReg.nctaidY, 1, 65535),
    (SReg.ctaidY, 0, 65534),
    (SReg.nctaidZ, 1, 1),
    (SReg.ctaidZ, 0, 0)
  ]
    readDefs := []
    familyDefs := [fd_0, fd_1, fd_2, fd_3]
    folds := []
    writes := [w_0, w_1, w_2, w_3] }

end DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Numerics
