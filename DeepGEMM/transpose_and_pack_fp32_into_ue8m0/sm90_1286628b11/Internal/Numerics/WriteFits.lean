import Reconstruct.Numerics.FwdReplay
import Reconstruct.Numerics.GemmReplay
import DeepGEMM.transpose_and_pack_fp32_into_ue8m0.sm90_1286628b11.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `transpose_and_pack_fp32_into_ue8m0` (sm90, `1286628b11`).

All floating-point / TensorCore / online-softmax potential-function bounds & tolerance inequalities
are verified strictly inside Lean's kernel via balanced `CheckTree` chunks (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.Numerics.Gemm
open DeepGEMM.transpose_and_pack_fp32_into_ue8m0.«1286628b11».Numerics

namespace DeepGEMM.transpose_and_pack_fp32_into_ue8m0.«1286628b11».Numerics

private abbrev seC := @ShiftExact.const
private abbrev seU := @ShiftExact.unknown
private abbrev seV := @ShiftExact.var
private abbrev se1 := @ShiftExact.app1
private abbrev se2 := @ShiftExact.app2
private abbrev se3 := @ShiftExact.app3
private abbrev stC := @SubstTidSafe.const
private abbrev stV := @SubstTidSafe.var
private abbrev stU := @SubstTidSafe.unknown
private abbrev st1 := @SubstTidSafe.app1
private abbrev st2 := @SubstTidSafe.app2
private abbrev st2MF := @SubstTidSafe.app2_mmaAcc_family
private abbrev st2MR := @SubstTidSafe.app2_mmaAcc_read
private abbrev st3F := @SubstTidSafe.app3_family
private abbrev st3 := @SubstTidSafe.app3
private abbrev stSub := @SubstTidSafe.substTid


private theorem rd_mem_0 : rd_0 ∈ summary.readDefs := mem_of_idxFast 0 rfl
private theorem rd_mem_1 : rd_1 ∈ summary.readDefs := mem_of_idxFast 1 rfl
private theorem rd_mem_2 : rd_2 ∈ summary.readDefs := mem_of_idxFast 2 rfl
private theorem rd_mem_3 : rd_3 ∈ summary.readDefs := mem_of_idxFast 3 rfl
private theorem rd_mem_4 : rd_4 ∈ summary.readDefs := mem_of_idxFast 4 rfl
private theorem fd_mem_0 : fd_0 ∈ summary.familyDefs := mem_of_idxFast 0 rfl
private theorem fd_mem_1 : fd_1 ∈ summary.familyDefs := mem_of_idxFast 1 rfl

private noncomputable def chk_0 : CheckTree :=
  CheckTree.node (CheckTree.node (CheckTree.node (
  CheckTree.leaf ((idxListLen (SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 31 0)) (SymTerm.const 1)) (SymTerm.const 0)) == some 1))) (
  CheckTree.leaf ((idxListLen (t_20) == some 1)))) (CheckTree.node (
  CheckTree.leaf ((idxListLen (t_39) == some 1))) (
  CheckTree.leaf ((idxListLen (t_58) == some 1))))) (CheckTree.node (CheckTree.node (
  CheckTree.leaf ((idxListLen (t_77) == some 1))) (
  CheckTree.leaf (WriteDyEst.Fits WriteDyEst.exact (none)))) (CheckTree.node (
  CheckTree.leaf (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV)) (
  CheckTree.leaf (checkExactDagSubstTidSafe exactF2 exactF3))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem chk_0_ok : chk_0.allTrue = true := by decide
private theorem cG_0 (n : Nat) : chk_0.get n = true := CheckTree.get_of_allTrue chk_0_ok n

private theorem ck_6 : ((idxListLen (SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 31 0)) (SymTerm.const 1)) (SymTerm.const 0)) == some 1)) = true := cG_0 0
private theorem ck_11 : ((idxListLen (t_20) == some 1)) = true := cG_0 4
private theorem ck_16 : ((idxListLen (t_39) == some 1)) = true := cG_0 2
private theorem ck_21 : ((idxListLen (t_58) == some 1)) = true := cG_0 6
private theorem ck_26 : ((idxListLen (t_77) == some 1)) = true := cG_0 1
private theorem ck_27 : (WriteDyEst.Fits WriteDyEst.exact (none)) = true := cG_0 5
private theorem ck_28 : (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV) = true := cG_0 3
private theorem ck_29 : (checkExactDagSubstTidSafe exactF2 exactF3) = true := cG_0 7

private theorem exactDag_se (i : Nat) : ShiftExact (dagTerm exactDag i) := decodeExactDag_shiftExact (f1s := exactF1) (f2s := exactF2) (f3s := exactF3) (vs := exactV) ck_28 i
private theorem exactDag_sts (i : Nat) : SubstTidSafe (dagTerm exactDag i) := decodeExactDag_substTidSafe (f2s := exactF2) (f3s := exactF3) ck_29 i

private theorem se_11 : ShiftExact (t_4) := se2 rfl (se1 rfl (seV rfl)) (se2 rfl (se1 rfl (se2 rfl (se2 rfl (se1 rfl (seV rfl)) (seC _)) (seC _))) (seC _))
private theorem se_15 : ShiftExact (t_85) := se2 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (se1 rfl se_11)) (seV rfl)
private theorem se_18 : ShiftExact (t_2) := se1 rfl (se2 rfl (se1 rfl (se2 rfl (se2 rfl (se1 rfl (seV rfl)) (seC _)) (seC _))) (seC _))
private theorem se_31 : ShiftExact (t_6) := se1 rfl (se1 rfl (se2 rfl (se2 rfl (se2 rfl se_18 (seC _)) (se1 rfl (se2 rfl se_11 (seC _)))) (seC _)))
private theorem se_65 : ShiftExact (t_8) := se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))
private theorem se_83 : ShiftExact (t_9) := se2 rfl (se2 rfl (se2 rfl (se2 rfl se_65 (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_31 (seC _)) (seC _)) (seC _))
private theorem se_89 : ShiftExact (t_12) := se2 rfl (se2 rfl (se3 rfl (seV rfl) (seC _) (seV rfl)) (seC _)) (seC _)
private theorem se_103 : ShiftExact (t_14) := se2 rfl (se2 rfl (se1 rfl (se2 rfl (se2 rfl se_83 (seC _)) se_89)) (se2 rfl se_83 (seC _))) (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_83 (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_83 (seC _)) (seC _)) (seC _))) se_31)
private theorem se_104 : ShiftExact (t_15) := se2 rfl (se2 rfl (se3 rfl (seV rfl) (seC _) (seV rfl)) (seC _)) (seC _)
private theorem se_109 : ShiftExact (t_17) := se2 rfl se_104 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104)
private theorem se_119 : ShiftExact (t_18) := se2 rfl (se2 rfl (se1 rfl (se2 rfl se_109 se_104)) (se2 rfl (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104) (seC _))) (se2 rfl (se1 rfl (se1 rfl (se2 rfl se_109 (seC _)))) se_31)
private theorem se_139 : ShiftExact (t_28) := se1 rfl (se1 rfl (se2 rfl (se2 rfl se_18 (se1 rfl (se2 rfl se_11 (seC _)))) (seC _)))
private theorem se_166 : ShiftExact (t_30) := se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))
private theorem se_182 : ShiftExact (t_31) := se2 rfl (se2 rfl (se2 rfl (se2 rfl se_166 (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_139 (seC _)) (seC _)) (seC _))
private theorem se_195 : ShiftExact (t_34) := se2 rfl (se2 rfl (se1 rfl (se2 rfl (se2 rfl se_182 (seC _)) se_89)) (se2 rfl se_182 (seC _))) (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_182 (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_182 (seC _)) (seC _)) (seC _))) se_139)
private theorem se_200 : ShiftExact (t_36) := se2 rfl se_104 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104)
private theorem se_209 : ShiftExact (t_37) := se2 rfl (se2 rfl (se1 rfl (se2 rfl se_200 se_104)) (se2 rfl (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104) (seC _))) (se2 rfl (se1 rfl (se1 rfl (se2 rfl se_200 (seC _)))) se_139)
private theorem se_224 : ShiftExact (t_47) := se1 rfl (se1 rfl (se2 rfl (se2 rfl (se2 rfl se_18 (seC _)) (se1 rfl (se2 rfl se_11 (seC _)))) (seC _)))
private theorem se_251 : ShiftExact (t_49) := se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))
private theorem se_267 : ShiftExact (t_50) := se2 rfl (se2 rfl (se2 rfl (se2 rfl se_251 (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_224 (seC _)) (seC _)) (seC _))
private theorem se_280 : ShiftExact (t_53) := se2 rfl (se2 rfl (se1 rfl (se2 rfl (se2 rfl se_267 (seC _)) se_89)) (se2 rfl se_267 (seC _))) (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_267 (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_267 (seC _)) (seC _)) (seC _))) se_224)
private theorem se_285 : ShiftExact (t_55) := se2 rfl se_104 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104)
private theorem se_294 : ShiftExact (t_56) := se2 rfl (se2 rfl (se1 rfl (se2 rfl se_285 se_104)) (se2 rfl (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104) (seC _))) (se2 rfl (se1 rfl (se1 rfl (se2 rfl se_285 (seC _)))) se_224)
private theorem se_308 : ShiftExact (t_66) := se1 rfl (se1 rfl (se2 rfl (se2 rfl (se2 rfl se_18 (seC _)) (se1 rfl (se2 rfl se_11 (seC _)))) (seC _)))
private theorem se_335 : ShiftExact (t_68) := se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))
private theorem se_351 : ShiftExact (t_69) := se2 rfl (se2 rfl (se2 rfl (se2 rfl se_335 (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))) (se2 rfl (se2 rfl (se2 rfl se_308 (seC _)) (seC _)) (seC _))
private theorem se_364 : ShiftExact (t_72) := se2 rfl (se2 rfl (se1 rfl (se2 rfl (se2 rfl se_351 (seC _)) se_89)) (se2 rfl se_351 (seC _))) (se2 rfl (se2 rfl (se2 rfl (se2 rfl se_351 (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl se_351 (seC _)) (seC _)) (seC _))) se_308)
private theorem se_369 : ShiftExact (t_74) := se2 rfl se_104 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104)
private theorem se_378 : ShiftExact (t_75) := se2 rfl (se2 rfl (se1 rfl (se2 rfl se_369 se_104)) (se2 rfl (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104) (seC _))) (se2 rfl (se1 rfl (se1 rfl (se2 rfl se_369 (seC _)))) se_308)

private theorem efam_shift_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_1.indices.length) :
    ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) M0 WriteDyEst.exact fd_1.body := by
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := hsh0.envAtIndices fd_1.depth tv kv fd_1.indices isv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh; have _ := his
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) M0 WriteDyEst.exact (t_84) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl (exactDag_se 28)).1).trans ((shiftVal_of_noRounding hsh (se1 rfl (exactDag_se 28)).1 (se1 rfl (exactDag_se 28)).2).symm.trans hv)
  exact hw_0

private theorem efam_shift_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_0.indices.length) :
    ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) M0 WriteDyEst.exact fd_0.body := by
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := hsh0.envAtIndices fd_0.depth tv kv fd_0.indices isv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh; have _ := his
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 26 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (SymTerm.app2 (Fn2.idxCons) (SymTerm.app2 (Fn2.ibin (IBin.mulLo) { basic := Basic.u, width := Width.w64 }) (SymTerm.var (Var.partIndex 31 0)) (SymTerm.const 1)) (SymTerm.const 0))) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh fd_mem_1 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)).1 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)).2 (beq_iff_eq.mp ck_6) (fun tv kv isv his => efam_shift_1_holds hruns hsh0 hshRuns tv kv isv his)
  exact hw_0

private theorem erd_shift_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 WriteDyEst.exact rd_1.body := by
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_1.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_1.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_1.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_1.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) := hsh0.envAt rd_1.depth tv kv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 WriteDyEst.exact (t_27) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl (exactDag_se 22)).1).trans ((shiftVal_of_noRounding hsh (se1 rfl (exactDag_se 22)).1 (se1 rfl (exactDag_se 22)).2).symm.trans hv)
  exact hw_0

private theorem erd_shift_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact rd_0.body := by
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_0.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_0.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_0.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_0.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) := hsh0.envAt rd_0.depth tv kv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_19) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_103 (se1 rfl se_119)).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_103 (se1 rfl se_119)).1 (se2 rfl se_103 (se1 rfl se_119)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_21) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh fd_mem_0 (se2 rfl se_83 (seC _)).1 (se2 rfl se_83 (seC _)).2 (seV rfl).1 (seV rfl).2 (se2 rfl (se2 rfl (se2 rfl se_83 (seC _)) (seC _)) (seC _)).1 (se2 rfl (se2 rfl (se2 rfl se_83 (seC _)) (seC _)) (seC _)).2 (beq_iff_eq.mp ck_11) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_22) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_119 (se2 rfl (se1 rfl se_103) (se2 rfl (se2 rfl se_83 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104)))).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_119 (se2 rfl (se1 rfl se_103) (se2 rfl (se2 rfl se_83 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104)))).1 (se2 rfl se_119 (se2 rfl (se1 rfl se_103) (se2 rfl (se2 rfl se_83 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104)))).2).symm.trans hv)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_16) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104).1).trans ((shiftVal_of_noRounding hsh (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104).1 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_31)) (seC _)) se_104).2).symm.trans hv)
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_23) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_1 hw_3 hw_4 (fun tv kv => erd_shift_1_holds hruns hsh0 hshRuns tv kv)
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_24) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl se_31).1).trans ((shiftVal_of_noRounding hsh (se1 rfl se_31).1 (se1 rfl se_31).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_25) := rule_shift_exact_selp hw_2 hw_5 hw_6
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 WriteDyEst.exact (t_26) := rule_shift_exact_selp hw_0 hw_1 hw_7
  exact hw_8

private theorem erd_shift_2_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact rd_2.body := by
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_2.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_2.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_2.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_2.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) := hsh0.envAt rd_2.depth tv kv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_38) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_195 (se1 rfl se_209)).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_195 (se1 rfl se_209)).1 (se2 rfl se_195 (se1 rfl se_209)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_40) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh fd_mem_0 (se2 rfl se_182 (seC _)).1 (se2 rfl se_182 (seC _)).2 (seV rfl).1 (seV rfl).2 (se2 rfl (se2 rfl (se2 rfl se_182 (seC _)) (seC _)) (seC _)).1 (se2 rfl (se2 rfl (se2 rfl se_182 (seC _)) (seC _)) (seC _)).2 (beq_iff_eq.mp ck_16) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_41) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_209 (se2 rfl (se1 rfl se_195) (se2 rfl (se2 rfl se_182 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104)))).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_209 (se2 rfl (se1 rfl se_195) (se2 rfl (se2 rfl se_182 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104)))).1 (se2 rfl se_209 (se2 rfl (se1 rfl se_195) (se2 rfl (se2 rfl se_182 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104)))).2).symm.trans hv)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_35) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104).1).trans ((shiftVal_of_noRounding hsh (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104).1 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_139)) (seC _)) se_104).2).symm.trans hv)
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_42) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_1 hw_3 hw_4 (fun tv kv => erd_shift_1_holds hruns hsh0 hshRuns tv kv)
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_43) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl se_139).1).trans ((shiftVal_of_noRounding hsh (se1 rfl se_139).1 (se1 rfl se_139).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_44) := rule_shift_exact_selp hw_2 hw_5 hw_6
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 WriteDyEst.exact (t_45) := rule_shift_exact_selp hw_0 hw_1 hw_7
  exact hw_8

private theorem erd_shift_3_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact rd_3.body := by
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_3.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_3.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_3.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_3.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) := hsh0.envAt rd_3.depth tv kv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_57) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_280 (se1 rfl se_294)).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_280 (se1 rfl se_294)).1 (se2 rfl se_280 (se1 rfl se_294)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_59) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh fd_mem_0 (se2 rfl se_267 (seC _)).1 (se2 rfl se_267 (seC _)).2 (seV rfl).1 (seV rfl).2 (se2 rfl (se2 rfl (se2 rfl se_267 (seC _)) (seC _)) (seC _)).1 (se2 rfl (se2 rfl (se2 rfl se_267 (seC _)) (seC _)) (seC _)).2 (beq_iff_eq.mp ck_21) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_60) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_294 (se2 rfl (se1 rfl se_280) (se2 rfl (se2 rfl se_267 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104)))).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_294 (se2 rfl (se1 rfl se_280) (se2 rfl (se2 rfl se_267 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104)))).1 (se2 rfl se_294 (se2 rfl (se1 rfl se_280) (se2 rfl (se2 rfl se_267 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104)))).2).symm.trans hv)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_54) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104).1).trans ((shiftVal_of_noRounding hsh (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104).1 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_224)) (seC _)) se_104).2).symm.trans hv)
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_61) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_1 hw_3 hw_4 (fun tv kv => erd_shift_1_holds hruns hsh0 hshRuns tv kv)
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_62) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl se_224).1).trans ((shiftVal_of_noRounding hsh (se1 rfl se_224).1 (se1 rfl se_224).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_63) := rule_shift_exact_selp hw_2 hw_5 hw_6
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 WriteDyEst.exact (t_64) := rule_shift_exact_selp hw_0 hw_1 hw_7
  exact hw_8

private theorem erd_shift_4_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact rd_4.body := by
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_4.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_4.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_4.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_4.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) := hsh0.envAt rd_4.depth tv kv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_76) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_364 (se1 rfl se_378)).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_364 (se1 rfl se_378)).1 (se2 rfl se_364 (se1 rfl se_378)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_78) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh fd_mem_0 (se2 rfl se_351 (seC _)).1 (se2 rfl se_351 (seC _)).2 (seV rfl).1 (seV rfl).2 (se2 rfl (se2 rfl (se2 rfl se_351 (seC _)) (seC _)) (seC _)).1 (se2 rfl (se2 rfl (se2 rfl se_351 (seC _)) (seC _)) (seC _)).2 (beq_iff_eq.mp ck_26) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_79) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_378 (se2 rfl (se1 rfl se_364) (se2 rfl (se2 rfl se_351 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104)))).1).trans ((shiftVal_of_noRounding hsh (se2 rfl se_378 (se2 rfl (se1 rfl se_364) (se2 rfl (se2 rfl se_351 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104)))).1 (se2 rfl se_378 (se2 rfl (se1 rfl se_364) (se2 rfl (se2 rfl se_351 (seC _)) (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104)))).2).symm.trans hv)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_73) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104).1).trans ((shiftVal_of_noRounding hsh (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104).1 (se2 rfl (se2 rfl (se1 rfl (se1 rfl se_308)) (seC _)) se_104).2).symm.trans hv)
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_80) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_1 hw_3 hw_4 (fun tv kv => erd_shift_1_holds hruns hsh0 hshRuns tv kv)
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_81) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl se_308).1).trans ((shiftVal_of_noRounding hsh (se1 rfl se_308).1 (se1 rfl se_308).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_82) := rule_shift_exact_selp hw_2 hw_5 hw_6
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 WriteDyEst.exact (t_83) := rule_shift_exact_selp hw_0 hw_1 hw_7
  exact hw_8

private theorem write_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_0 envHw0 M0) (htid : ThreadIn summary.ntid envHw0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact w_0.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := htid; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_86) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).1 (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.var (Var.tid)) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seV rfl).1).trans ((shiftVal_of_noRounding hsh0 (seV rfl).1 (seV rfl).2).symm.trans hv)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.var (Var.iter 0)) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seV rfl).1).trans ((shiftVal_of_noRounding hsh0 (seV rfl).1 (seV rfl).2).symm.trans hv)
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app2 (Fn2.readOf 0 92 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_0 hw_2 hw_3 (fun tv kv => erd_shift_0_holds hruns hsh0 hshRuns tv kv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_87) := rule_shift_exact_selp hw_0 hw_1 hw_4
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 15) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_88) := rule_shift_exact_app2 hsh0 rfl hw_5 hw_6
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_89) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_15 (se2 rfl (se1 rfl (seV rfl)) (seC _))).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_15 (se2 rfl (se1 rfl (seV rfl)) (seC _))).1 (se2 rfl se_15 (se2 rfl (se1 rfl (seV rfl)) (seC _))).2).symm.trans hv)
  have hw_9 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app2 (Fn2.readOf 0 77 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_2 hw_2 hw_3 (fun tv kv => erd_shift_2_holds hruns hsh0 hshRuns tv kv)
  have hw_10 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_90) := rule_shift_exact_selp hw_8 hw_1 hw_9
  have hw_11 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 23) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_12 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_91) := rule_shift_exact_app2 hsh0 rfl hw_10 hw_11
  have hw_13 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_92) := rule_shift_exact_app2 hsh0 rfl hw_7 hw_12
  have hw_14 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_93) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).1 (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).2).symm.trans hv)
  have hw_15 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app2 (Fn2.readOf 0 107 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_3 hw_2 hw_3 (fun tv kv => erd_shift_3_holds hruns hsh0 hshRuns tv kv)
  have hw_16 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_94) := rule_shift_exact_selp hw_14 hw_1 hw_15
  have hw_17 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 7) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_18 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_95) := rule_shift_exact_app2 hsh0 rfl hw_16 hw_17
  have hw_19 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_96) := rule_shift_exact_app2 hsh0 rfl hw_13 hw_18
  have hw_20 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_97) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).1 (se2 rfl se_15 (se2 rfl (se2 rfl se_18 (seC _)) (seC _))).2).symm.trans hv)
  have hw_21 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app2 (Fn2.readOf 0 122 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) := rule_shift_exact_readCall hruns hshRuns hagS hagH rd_mem_4 hw_2 hw_3 (fun tv kv => erd_shift_4_holds hruns hsh0 hshRuns tv kv)
  have hw_22 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_98) := rule_shift_exact_selp hw_20 hw_1 hw_21
  have hw_23 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 1) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_24 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_99) := rule_shift_exact_app2 hsh0 rfl hw_22 hw_23
  have hw_25 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_100) := rule_shift_exact_app2 hsh0 rfl hw_19 hw_24
  exact hw_25

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  change w ∈ [w_0] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl
  · refine ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_27), fun unspecified hisa htc env M0 hreads hparams htid hruns hdreads _ => ?_⟩
    obtain ⟨hIntRanges, _⟩ := hruns.2.2.2.2.2.2.2
    exact ⟨WriteDyEst.exact, List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_0_holds hisa htc hparams hIntRanges hruns hdreads hreads htid (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

#print axioms write_fits

end DeepGEMM.transpose_and_pack_fp32_into_ue8m0.«1286628b11».Numerics
