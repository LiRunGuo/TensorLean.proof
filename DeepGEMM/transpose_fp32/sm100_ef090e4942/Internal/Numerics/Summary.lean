import Reconstruct.Numerics.FwdShift

/-! Static, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT)
Numerics summary for `transpose_fp32` (sm100, `sm100_ef090e4942`).
- Lowered module: `Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.smxx_layout.transpose_fp32.sm100.transpose_fp32`
- PTX: `compiled/CUDA/deepgemm/src/deep_gemm/include/deep_gemm/impls/smxx_layout/transpose_fp32/sm100/transpose_fp32.ptx` -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics PtxSem.Symbolic.Reconstruct.Numerics

namespace DeepGEMM.transpose_fp32.sm100_ef090e4942.Numerics
set_option maxRecDepth 200000
set_option linter.all false

private abbrev _u32 : ITy := ITy.mk Basic.u Width.w32
private abbrev _s32 : ITy := ITy.mk Basic.s Width.w32
private abbrev _u64 : ITy := ITy.mk Basic.u Width.w64
private abbrev _s64 : ITy := ITy.mk Basic.s Width.w64
private abbrev _m0 : FMods := FMods.mk none false false false false
noncomputable def exactF1 : List Fn1 := [Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16), Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32), Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64), Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32), Fn1.pnot]
noncomputable def exactF2 : List Fn2 := [Fn2.shl { basic := Basic.b, width := Width.w32 }, Fn2.ibin (IBin.sub) _s32, Fn2.ibin (IBin.min) _u32, Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }, Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }, Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }, Fn2.ibin (IBin.sub) _u32, Fn2.ibin (IBin.rem) _u32, Fn2.ibin (IBin.div) _u32, Fn2.shl _u64, Fn2.ibin (IBin.add) _u32, Fn2.ibin (IBin.and) _u64, Fn2.setp (Cmp.ge) _u32, Fn2.setp (Cmp.lt) _u64, Fn2.pbin (PBin.and), Fn2.ibin (IBin.and) { basic := Basic.b, width := Width.w64 }, Fn2.shr _u64, Fn2.ibin (IBin.mulLo) { basic := Basic.b, width := Width.w32 }, Fn2.ibin (IBin.add) { basic := Basic.b, width := Width.w32 }, Fn2.setp (Cmp.eq) _s64, Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }]
noncomputable def exactF3 : List Fn3 := [Fn3.madLo _s32]
noncomputable def exactV  : List Var := [Var.tid, Var.param 16 (Width.w32), Var.sreg (SReg.ctaidX)]
noncomputable def exactC  : List ℤ   := [6, 64, 33, 2, 0, 132, 16, 4, 9, 3, 511, 2048, 7, 63, 512, 1024, 1536]
noncomputable def exactDagBlob : String := "1,0;3,0,0;1,1;1,2;0,0;4,0,3,4;4,1,2,5;0,1;4,2,6,7;3,0,8;4,3,1,9;4,4,10,9;4,5,1,11;3,1,12;0,2;3,1,10;5,0,13,14,15;0,3;4,0,16,17;3,2,18;3,3,19;0,4;4,6,20,21;0,5;4,7,22,23;0,6;4,7,24,25;0,7;4,8,26,27;0,8;4,9,28,29;4,8,24,25;4,10,30,31;4,8,22,23;0,9;4,9,33,34;4,10,32,35;0,10;4,11,36,37;4,0,8,34;4,12,38,39;3,4,40;0,11;4,13,36,42;4,14,41,43;0,12;4,15,36,45;4,0,46,27;4,16,36,34;0,13;4,15,48,49;4,17,50,23;4,18,47,51;4,16,36,29;4,15,53,34;4,0,54,17;4,18,52,55;4,19,56,20;4,14,44,57;0,14;4,20,0,59;3,0,60;4,3,61,9;4,4,62,9;4,5,61,63;3,1,64;3,1,62;5,0,65,14,66;4,0,67,17;3,2,68;3,3,69;4,6,70,21;4,7,71,23;4,7,72,25;4,8,73,27;4,9,74,29;4,8,72,25;4,10,75,76;4,8,71,23;4,9,78,34;4,10,77,79;4,11,80,37;4,12,81,39;3,4,82;4,13,80,42;4,14,83,84;4,15,80,45;4,0,86,27;4,16,80,34;4,15,88,49;4,17,89,23;4,18,87,90;4,16,80,29;4,15,92,34;4,0,93,17;4,18,91,94;4,19,95,70;4,14,85,96;0,15;4,20,0,98;3,0,99;4,3,100,9;4,4,101,9;4,5,100,102;3,1,103;3,1,101;5,0,104,14,105;4,0,106,17;3,2,107;3,3,108;4,6,109,21;4,7,110,23;4,7,111,25;4,8,112,27;4,9,113,29;4,8,111,25;4,10,114,115;4,8,110,23;4,9,117,34;4,10,116,118;4,11,119,37;4,12,120,39;3,4,121;4,13,119,42;4,14,122,123;4,15,119,45;4,0,125,27;4,16,119,34;4,15,127,49;4,17,128,23;4,18,126,129;4,16,119,29;4,15,131,34;4,0,132,17;4,18,130,133;4,19,134,109;4,14,124,135;0,16;4,20,0,137;3,0,138;4,3,139,9;4,4,140,9;4,5,139,141;3,1,142;3,1,140;5,0,143,14,144;4,0,145,17;3,2,146;3,3,147;4,6,148,21;4,7,149,23;4,7,150,25;4,8,151,27;4,9,152,29;4,8,150,25;4,10,153,154;4,8,149,23;4,9,156,34;4,10,155,157;4,11,158,37;4,12,159,39;3,4,160;4,13,158,42;4,14,161,162;4,15,158,45;4,0,164,27;4,16,158,34;4,15,166,49;4,17,167,23;4,18,165,168;4,16,158,29;4,15,170,34;4,0,171,17;4,18,169,172;4,19,173,148;4,14,163,174"
noncomputable def exactDag : Array SymTerm := decodeExactDag exactF1 exactF2 exactF3 exactV exactC exactDagBlob

noncomputable def t_0 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (SymTerm.var (Var.tid))
noncomputable def t_1 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.min) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w32 }) (SymTerm.var (Var.param 16 (Width.w32))) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 6))) (SymTerm.const 64)
noncomputable def t_2 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t_1)
noncomputable def t_3 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t_0) (t_2)
noncomputable def t_4 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t_0) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t_3) (t_2)))) (SymTerm.const 33) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t_3))) (SymTerm.const 2)))
noncomputable def t_5 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_4) (SymTerm.const 0)
noncomputable def t_6 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_5) (SymTerm.const 132)
noncomputable def t_7 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_6) (SymTerm.const 16)) (SymTerm.const 4)) (SymTerm.const 9)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_6) (SymTerm.const 16))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_5) (SymTerm.const 132)) (SymTerm.const 3))
noncomputable def t_8 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t_7) (SymTerm.const 511)
noncomputable def t_9 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_7) (SymTerm.const 9)) (SymTerm.const 3)) (SymTerm.const 0)
noncomputable def t_10 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 33 0) (t_8) (SymTerm.var (Var.iter 0)) (t_9)
noncomputable def t_11 : SymTerm := SymTerm.app1 (Fn1.initShared (Width.w32)) (t_4)
noncomputable def t_12 : SymTerm := SymTerm.app3 (Fn3.selp) ((dagTerm exactDag 58)) (t_10) (t_11)
noncomputable def t_13 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 512)
noncomputable def t_14 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t_13)
noncomputable def t_15 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t_14) (t_2)
noncomputable def t_16 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t_14) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t_15) (t_2)))) (SymTerm.const 33) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t_15))) (SymTerm.const 2)))
noncomputable def t_17 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_16) (SymTerm.const 0)
noncomputable def t_18 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_17) (SymTerm.const 132)
noncomputable def t_19 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_18) (SymTerm.const 16)) (SymTerm.const 4)) (SymTerm.const 9)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_18) (SymTerm.const 16))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_17) (SymTerm.const 132)) (SymTerm.const 3))
noncomputable def t_20 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t_19) (SymTerm.const 511)
noncomputable def t_21 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_19) (SymTerm.const 9)) (SymTerm.const 3)) (SymTerm.const 0)
noncomputable def t_22 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 33 0) (t_20) (SymTerm.var (Var.iter 0)) (t_21)
noncomputable def t_23 : SymTerm := SymTerm.app1 (Fn1.initShared (Width.w32)) (t_16)
noncomputable def t_24 : SymTerm := SymTerm.app3 (Fn3.selp) ((dagTerm exactDag 97)) (t_22) (t_23)
noncomputable def t_25 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1024)
noncomputable def t_26 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t_25)
noncomputable def t_27 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t_26) (t_2)
noncomputable def t_28 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t_26) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t_27) (t_2)))) (SymTerm.const 33) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t_27))) (SymTerm.const 2)))
noncomputable def t_29 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_28) (SymTerm.const 0)
noncomputable def t_30 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_29) (SymTerm.const 132)
noncomputable def t_31 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_30) (SymTerm.const 16)) (SymTerm.const 4)) (SymTerm.const 9)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_30) (SymTerm.const 16))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_29) (SymTerm.const 132)) (SymTerm.const 3))
noncomputable def t_32 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t_31) (SymTerm.const 511)
noncomputable def t_33 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_31) (SymTerm.const 9)) (SymTerm.const 3)) (SymTerm.const 0)
noncomputable def t_34 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 33 0) (t_32) (SymTerm.var (Var.iter 0)) (t_33)
noncomputable def t_35 : SymTerm := SymTerm.app1 (Fn1.initShared (Width.w32)) (t_28)
noncomputable def t_36 : SymTerm := SymTerm.app3 (Fn3.selp) ((dagTerm exactDag 136)) (t_34) (t_35)
noncomputable def t_37 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.or) { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 1536)
noncomputable def t_38 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w16) (Width.w16)) (t_37)
noncomputable def t_39 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w16 }) (t_38) (t_2)
noncomputable def t_40 : SymTerm := SymTerm.app1 (Fn1.cvt false (Width.w64) false (Width.w32) (Width.w32)) (SymTerm.app1 (Fn1.cvt false (Width.w32) false (Width.w64) (Width.w64)) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.app3 (Fn3.madLo { basic := Basic.s, width := Width.w32 }) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.s, width := Width.w16 }) (t_38) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.s, width := Width.w16 }) (t_39) (t_2)))) (SymTerm.const 33) (SymTerm.app1 (Fn1.cvt false (Width.w16) false (Width.w32) (Width.w32)) (t_39))) (SymTerm.const 2)))
noncomputable def t_41 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.sub) { basic := Basic.u, width := Width.w32 }) (t_40) (SymTerm.const 0)
noncomputable def t_42 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_41) (SymTerm.const 132)
noncomputable def t_43 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.ibin (IBin.rem) { basic := Basic.u, width := Width.w32 }) (t_42) (SymTerm.const 16)) (SymTerm.const 4)) (SymTerm.const 9)) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_42) (SymTerm.const 16))) (SymTerm.app2 (Fn2.shl { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.div) { basic := Basic.u, width := Width.w32 }) (t_41) (SymTerm.const 132)) (SymTerm.const 3))
noncomputable def t_44 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (t_43) (SymTerm.const 511)
noncomputable def t_45 : SymTerm := SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.and) { basic := Basic.u, width := Width.w64 }) (SymTerm.app2 (Fn2.shr { basic := Basic.u, width := Width.w64 }) (t_43) (SymTerm.const 9)) (SymTerm.const 3)) (SymTerm.const 0)
noncomputable def t_46 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 33 0) (t_44) (SymTerm.var (Var.iter 0)) (t_45)
noncomputable def t_47 : SymTerm := SymTerm.app1 (Fn1.initShared (Width.w32)) (t_40)
noncomputable def t_48 : SymTerm := SymTerm.app3 (Fn3.selp) ((dagTerm exactDag 175)) (t_46) (t_47)
noncomputable def t_49 : SymTerm := SymTerm.app3 (Fn3.familyReadOf 0 26 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 33 0)) (SymTerm.const 1)) (SymTerm.const 0))
noncomputable def t_50 : SymTerm := SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.var (Var.param 0 (Width.w64))) (SymTerm.app2 (Fn2.ibin (IBin.add) { basic := Basic.s, width := Width.w64 }) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidY))) (SymTerm.const 7)) (SymTerm.var (Var.param 16 (Width.w32)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.sreg (SReg.ctaidX))) (SymTerm.const 8192)))) (SymTerm.app2 (Fn2.mulWide { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (SymTerm.const 16))) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 26 0)) (SymTerm.const 4))
noncomputable def t_51 : SymTerm := SymTerm.app2 (Fn2.shl { basic := Basic.b, width := Width.w32 }) (t_1) (SymTerm.const 5)
noncomputable def t_52 : SymTerm := SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (SymTerm.var (Var.tid)) (t_51))
noncomputable def t_53 : SymTerm := SymTerm.app2 (Fn2.readOf 0 54 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
noncomputable def t_54 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_52) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t_13) (t_51)))
noncomputable def t_55 : SymTerm := SymTerm.app2 (Fn2.readOf 0 73 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
noncomputable def t_56 : SymTerm := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_54) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t_25) (t_51)))
noncomputable def t_57 : SymTerm := SymTerm.app2 (Fn2.readOf 0 92 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))
noncomputable def t_58 : SymTerm := SymTerm.app2 (Fn2.readOf 0 111 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))

noncomputable def rd_0 : ReadDefSummary :=
  { group := 0, site := 54, part := 0, depth := 0,
    indices := [],
    body := t_12,
    reads := [] }
noncomputable def rd_1 : ReadDefSummary :=
  { group := 0, site := 73, part := 0, depth := 0,
    indices := [],
    body := t_24,
    reads := [] }
noncomputable def rd_2 : ReadDefSummary :=
  { group := 0, site := 92, part := 0, depth := 0,
    indices := [],
    body := t_36,
    reads := [] }
noncomputable def rd_3 : ReadDefSummary :=
  { group := 0, site := 111, part := 0, depth := 0,
    indices := [],
    body := t_48,
    reads := [] }
noncomputable def fd_0 : ReadDefSummary :=
  { group := 0, site := 33, part := 0, depth := 0,
    indices := [Var.partIndex 33 0],
    body := t_49,
    reads := [] }
noncomputable def fd_1 : ReadDefSummary :=
  { group := 0, site := 26, part := 0, depth := 0,
    indices := [Var.partIndex 26 0],
    body := SymTerm.app1 (Fn1.initCell (Width.w32)) (t_50),
    reads := [
      { addr := t_50, width := Width.w32, span := 1, view := 0 }
    ] }
noncomputable def w_0 : WriteSummary :=
  { site := 58, outputView := 0, outputName := "output 0", span := 1,
    guard := t_52,
    ptxValue := t_53,
    ptxReads := [],
    tolerance := none }
noncomputable def w_1 : WriteSummary :=
  { site := 77, outputView := 0, outputName := "output 0", span := 1,
    guard := t_54,
    ptxValue := t_55,
    ptxReads := [],
    tolerance := none }
noncomputable def w_2 : WriteSummary :=
  { site := 96, outputView := 0, outputName := "output 0", span := 1,
    guard := t_56,
    ptxValue := t_57,
    ptxReads := [],
    tolerance := none }
noncomputable def w_3 : WriteSummary :=
  { site := 115, outputView := 0, outputName := "output 0", span := 1,
    guard := SymTerm.app2 (Fn2.pbin (PBin.and)) (t_56) (SymTerm.app1 (Fn1.pnot) (SymTerm.app2 (Fn2.setp (Cmp.ge) { basic := Basic.u, width := Width.w32 }) (t_37) (t_51))),
    ptxValue := t_58,
    ptxReads := [],
    tolerance := none }

set_option maxRecDepth 200000 in
noncomputable def summary : KernelNumericsSummary :=
  { ntid := 512
    inputViews := [
    { position := 0, name := "input.sf", fmt := some .fp32, intInfo := none }
  ]
    inputRanges := [
    ("input.sf", { lo := ({ num := 1, den := 4480000, den_nz := by decide, reduced := by decide } : ℚ), hi := ({ num := 3, den := 112, den_nz := by decide, reduced := by decide } : ℚ), negInf := false })
  ]
    floatParams := []
    intParams := []
    sregRanges := [
    (SReg.nctaidX, 1, 67108864),
    (SReg.ctaidX, 0, 67108863),
    (SReg.nctaidZ, 1, 1),
    (SReg.ctaidZ, 0, 0)
  ]
    readDefs := [rd_0, rd_1, rd_2, rd_3]
    familyDefs := [fd_0, fd_1]
    folds := []
    writes := [w_0, w_1, w_2, w_3] }

end DeepGEMM.transpose_fp32.sm100_ef090e4942.Numerics
