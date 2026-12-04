import Reconstruct.Numerics.FwdReplay
import Reconstruct.Numerics.GemmReplay
import DeepGEMM.pack_fp32_into_ue8m0.sm90_572964f7c0.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `pack_fp32_into_ue8m0` (sm90, `572964f7c0`).

All floating-point / TensorCore / online-softmax potential-function bounds & tolerance inequalities
are verified strictly inside Lean's kernel via balanced `CheckTree` chunks (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.Numerics.Gemm
open DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Numerics

namespace DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Numerics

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


private theorem fd_mem_0 : fd_0 ∈ summary.familyDefs := mem_of_idxFast 0 rfl
private theorem fd_mem_1 : fd_1 ∈ summary.familyDefs := mem_of_idxFast 1 rfl
private theorem fd_mem_2 : fd_2 ∈ summary.familyDefs := mem_of_idxFast 2 rfl
private theorem fd_mem_3 : fd_3 ∈ summary.familyDefs := mem_of_idxFast 3 rfl

private noncomputable def chk_0 : CheckTree :=
  CheckTree.node (CheckTree.node (
  CheckTree.leaf ((idxListLen (t_6) == some 1))) (CheckTree.node (
  CheckTree.leaf (WriteDyEst.Fits WriteDyEst.exact (none))) (
  CheckTree.leaf ((idxListLen (t_21) == some 1))))) (CheckTree.node (CheckTree.node (
  CheckTree.leaf ((idxListLen (t_33) == some 1))) (
  CheckTree.leaf ((idxListLen (t_45) == some 1)))) (CheckTree.node (
  CheckTree.leaf (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV)) (
  CheckTree.leaf (checkExactDagSubstTidSafe exactF2 exactF3))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem chk_0_ok : chk_0.allTrue = true := by decide
private theorem cG_0 (n : Nat) : chk_0.get n = true := CheckTree.get_of_allTrue chk_0_ok n

private theorem ck_6 : ((idxListLen (t_6) == some 1)) = true := cG_0 0
private theorem ck_7 : (WriteDyEst.Fits WriteDyEst.exact (none)) = true := cG_0 2
private theorem ck_10 : ((idxListLen (t_21) == some 1)) = true := cG_0 6
private theorem ck_13 : ((idxListLen (t_33) == some 1)) = true := cG_0 1
private theorem ck_16 : ((idxListLen (t_45) == some 1)) = true := cG_0 5
private theorem ck_17 : (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV) = true := cG_0 3
private theorem ck_18 : (checkExactDagSubstTidSafe exactF2 exactF3) = true := cG_0 7

private theorem exactDag_se (i : Nat) : ShiftExact (dagTerm exactDag i) := decodeExactDag_shiftExact (f1s := exactF1) (f2s := exactF2) (f3s := exactF3) (vs := exactV) ck_17 i
private theorem exactDag_sts (i : Nat) : SubstTidSafe (dagTerm exactDag i) := decodeExactDag_substTidSafe (f2s := exactF2) (f3s := exactF3) ck_18 i

private theorem se_10 : ShiftExact (t_4) := se2 rfl (se1 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (se1 rfl (se2 rfl (seV rfl) (seC _))))) (seC _)

private theorem efam_shift_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_0.indices.length) :
    ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) M0 WriteDyEst.exact fd_0.body := by
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := hsh0.envAtIndices fd_0.depth tv kv fd_0.indices isv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh; have _ := his
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) M0 WriteDyEst.exact (t_0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl (exactDag_se 34)).1).trans ((shiftVal_of_noRounding hsh (se1 rfl (exactDag_se 34)).1 (se1 rfl (exactDag_se 34)).2).symm.trans hv)
  exact hw_0

private theorem efam_shift_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_1.indices.length) :
    ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) M0 WriteDyEst.exact fd_1.body := by
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := hsh0.envAtIndices fd_1.depth tv kv fd_1.indices isv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh; have _ := his
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) M0 WriteDyEst.exact (t_1) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl (exactDag_se 42)).1).trans ((shiftVal_of_noRounding hsh (se1 rfl (exactDag_se 42)).1 (se1 rfl (exactDag_se 42)).2).symm.trans hv)
  exact hw_0

private theorem efam_shift_2_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_2.indices.length) :
    ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) M0 WriteDyEst.exact fd_2.body := by
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_2.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_2.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) := hsh0.envAtIndices fd_2.depth tv kv fd_2.indices isv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh; have _ := his
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) M0 WriteDyEst.exact (t_2) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl (exactDag_se 51)).1).trans ((shiftVal_of_noRounding hsh (se1 rfl (exactDag_se 51)).1 (se1 rfl (exactDag_se 51)).2).symm.trans hv)
  exact hw_0

private theorem efam_shift_3_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_3.indices.length) :
    ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) M0 WriteDyEst.exact fd_3.body := by
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_3.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_3.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) := hsh0.envAtIndices fd_3.depth tv kv fd_3.indices isv
  have _ := hruns; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH; have _ := hsh; have _ := his
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) M0 WriteDyEst.exact (t_3) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se1 rfl (exactDag_se 60)).1).trans ((shiftVal_of_noRounding hsh (se1 rfl (exactDag_se 60)).1 (se1 rfl (exactDag_se 60)).2).symm.trans hv)
  exact hw_0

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
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_5) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_0 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_6) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_7) := rule_shift_exact_selp hw_0 hw_1 hw_2
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 15) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_8) := rule_shift_exact_app2 hsh0 rfl hw_3 hw_4
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_9) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_10 (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_10 (seV rfl)).1 (se2 rfl se_10 (seV rfl)).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_1 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_6) (fun tv kv isv his => efam_shift_1_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_10) := rule_shift_exact_selp hw_6 hw_1 hw_7
  have hw_9 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 23) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_10 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_11) := rule_shift_exact_app2 hsh0 rfl hw_8 hw_9
  have hw_11 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_12) := rule_shift_exact_app2 hsh0 rfl hw_5 hw_10
  have hw_12 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_13) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_13 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_2 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_6) (fun tv kv isv his => efam_shift_2_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_14 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_14) := rule_shift_exact_selp hw_12 hw_1 hw_13
  have hw_15 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 7) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_16 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_15) := rule_shift_exact_app2 hsh0 rfl hw_14 hw_15
  have hw_17 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_16) := rule_shift_exact_app2 hsh0 rfl hw_11 hw_16
  have hw_18 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_17) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_19 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_6)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_3 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_6) (fun tv kv isv his => efam_shift_3_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_20 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_18) := rule_shift_exact_selp hw_18 hw_1 hw_19
  have hw_21 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 1) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_22 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_19) := rule_shift_exact_app2 hsh0 rfl hw_20 hw_21
  have hw_23 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_20) := rule_shift_exact_app2 hsh0 rfl hw_17 hw_22
  exact hw_23

private theorem write_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_1 envHw0 M0) (htid : ThreadIn summary.ntid envHw0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact w_1.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := htid; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_5) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_0 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_10) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_22) := rule_shift_exact_selp hw_0 hw_1 hw_2
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 15) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_23) := rule_shift_exact_app2 hsh0 rfl hw_3 hw_4
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_9) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_10 (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_10 (seV rfl)).1 (se2 rfl se_10 (seV rfl)).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_1 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_10) (fun tv kv isv his => efam_shift_1_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_24) := rule_shift_exact_selp hw_6 hw_1 hw_7
  have hw_9 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 23) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_10 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_25) := rule_shift_exact_app2 hsh0 rfl hw_8 hw_9
  have hw_11 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_26) := rule_shift_exact_app2 hsh0 rfl hw_5 hw_10
  have hw_12 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_13) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_13 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_2 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_10) (fun tv kv isv his => efam_shift_2_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_14 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_27) := rule_shift_exact_selp hw_12 hw_1 hw_13
  have hw_15 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 7) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_16 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_28) := rule_shift_exact_app2 hsh0 rfl hw_14 hw_15
  have hw_17 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_29) := rule_shift_exact_app2 hsh0 rfl hw_11 hw_16
  have hw_18 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_17) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_19 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_21)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_3 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_10) (fun tv kv isv his => efam_shift_3_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_20 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_30) := rule_shift_exact_selp hw_18 hw_1 hw_19
  have hw_21 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 1) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_22 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_31) := rule_shift_exact_app2 hsh0 rfl hw_20 hw_21
  have hw_23 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_32) := rule_shift_exact_app2 hsh0 rfl hw_17 hw_22
  exact hw_23

private theorem write_2_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_2 envHw0 M0) (htid : ThreadIn summary.ntid envHw0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact w_2.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := htid; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_5) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_0 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_13) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_34) := rule_shift_exact_selp hw_0 hw_1 hw_2
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 15) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_35) := rule_shift_exact_app2 hsh0 rfl hw_3 hw_4
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_9) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_10 (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_10 (seV rfl)).1 (se2 rfl se_10 (seV rfl)).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_1 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_13) (fun tv kv isv his => efam_shift_1_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_36) := rule_shift_exact_selp hw_6 hw_1 hw_7
  have hw_9 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 23) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_10 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_37) := rule_shift_exact_app2 hsh0 rfl hw_8 hw_9
  have hw_11 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_38) := rule_shift_exact_app2 hsh0 rfl hw_5 hw_10
  have hw_12 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_13) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_13 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_2 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_13) (fun tv kv isv his => efam_shift_2_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_14 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_39) := rule_shift_exact_selp hw_12 hw_1 hw_13
  have hw_15 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 7) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_16 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_40) := rule_shift_exact_app2 hsh0 rfl hw_14 hw_15
  have hw_17 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_41) := rule_shift_exact_app2 hsh0 rfl hw_11 hw_16
  have hw_18 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_17) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_19 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_33)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_3 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_13) (fun tv kv isv his => efam_shift_3_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_20 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_42) := rule_shift_exact_selp hw_18 hw_1 hw_19
  have hw_21 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 1) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_22 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_43) := rule_shift_exact_app2 hsh0 rfl hw_20 hw_21
  have hw_23 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_44) := rule_shift_exact_app2 hsh0 rfl hw_17 hw_22
  exact hw_23

private theorem write_3_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_3 envHw0 M0) (htid : ThreadIn summary.ntid envHw0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact w_3.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := htid; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_5) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_1 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 0) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_2 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 90 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_0 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_16) (fun tv kv isv his => efam_shift_0_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_3 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_46) := rule_shift_exact_selp hw_0 hw_1 hw_2
  have hw_4 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 15) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_5 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_47) := rule_shift_exact_app2 hsh0 rfl hw_3 hw_4
  have hw_6 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_9) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl se_10 (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl se_10 (seV rfl)).1 (se2 rfl se_10 (seV rfl)).2).symm.trans hv)
  have hw_7 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 66 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_1 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_16) (fun tv kv isv his => efam_shift_1_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_8 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_48) := rule_shift_exact_selp hw_6 hw_1 hw_7
  have hw_9 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 23) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_10 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_49) := rule_shift_exact_app2 hsh0 rfl hw_8 hw_9
  have hw_11 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_50) := rule_shift_exact_app2 hsh0 rfl hw_5 hw_10
  have hw_12 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_13) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_13 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 114 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_2 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_16) (fun tv kv isv his => efam_shift_2_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_14 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_51) := rule_shift_exact_selp hw_12 hw_1 hw_13
  have hw_15 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 7) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_16 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_52) := rule_shift_exact_app2 hsh0 rfl hw_14 hw_15
  have hw_17 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_53) := rule_shift_exact_app2 hsh0 rfl hw_11 hw_16
  have hw_18 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_17) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1).trans ((shiftVal_of_noRounding hsh0 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).1 (se2 rfl (se2 rfl se_10 (seC _)) (seV rfl)).2).symm.trans hv)
  have hw_19 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.app3 (Fn3.familyReadOf 0 138 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0)) (t_45)) := rule_shift_writeFamilyCall_anyT hruns hshRuns hagS hagH hsh0 fd_mem_3 (seV rfl).1 (seV rfl).2 (seV rfl).1 (seV rfl).2 (se2 rfl (seC _) (seC _)).1 (se2 rfl (seC _) (seC _)).2 (beq_iff_eq.mp ck_16) (fun tv kv isv his => efam_shift_3_holds hruns hsh0 hshRuns tv kv isv his)
  have hw_20 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_54) := rule_shift_exact_selp hw_18 hw_1 hw_19
  have hw_21 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (SymTerm.const 1) := by intro v hv; exact (hwVal_eq_evalVal unspecified _ M0 _ (seC _).1).trans ((shiftVal_of_noRounding hsh0 (seC _).1 (seC _).2).symm.trans hv)
  have hw_22 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_55) := rule_shift_exact_app2 hsh0 rfl hw_20 hw_21
  have hw_23 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 WriteDyEst.exact (t_56) := rule_shift_exact_app2 hsh0 rfl hw_17 hw_22
  exact hw_23

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  change w ∈ [w_0, w_1, w_2, w_3] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · refine ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_7), fun unspecified hisa htc env M0 hreads hparams htid hruns hdreads _ => ?_⟩
    obtain ⟨hIntRanges, _⟩ := hruns.2.2.2.2.2.2.2
    exact ⟨WriteDyEst.exact, List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_0_holds hisa htc hparams hIntRanges hruns hdreads hreads htid (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩
  · refine ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_7), fun unspecified hisa htc env M0 hreads hparams htid hruns hdreads _ => ?_⟩
    obtain ⟨hIntRanges, _⟩ := hruns.2.2.2.2.2.2.2
    exact ⟨WriteDyEst.exact, List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_1_holds hisa htc hparams hIntRanges hruns hdreads hreads htid (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩
  · refine ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_7), fun unspecified hisa htc env M0 hreads hparams htid hruns hdreads _ => ?_⟩
    obtain ⟨hIntRanges, _⟩ := hruns.2.2.2.2.2.2.2
    exact ⟨WriteDyEst.exact, List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_2_holds hisa htc hparams hIntRanges hruns hdreads hreads htid (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩
  · refine ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_7), fun unspecified hisa htc env M0 hreads hparams htid hruns hdreads _ => ?_⟩
    obtain ⟨hIntRanges, _⟩ := hruns.2.2.2.2.2.2.2
    exact ⟨WriteDyEst.exact, List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_3_holds hisa htc hparams hIntRanges hruns hdreads hreads htid (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

#print axioms write_fits

end DeepGEMM.pack_fp32_into_ue8m0.«572964f7c0».Numerics
