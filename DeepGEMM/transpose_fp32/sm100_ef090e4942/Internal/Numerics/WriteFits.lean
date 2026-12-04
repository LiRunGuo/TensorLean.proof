import Reconstruct.Numerics.InfReplay
import Reconstruct.Numerics.BoxCond
import Reconstruct.Numerics.FwdShift
import DeepGEMM.transpose_fp32.sm100_ef090e4942.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `transpose_fp32` (sm100, `sm100_ef090e4942`).

All floating-point error propagation & tolerance inequalities are verified strictly inside
Lean's kernel via ONE balanced `CheckTree` (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open DeepGEMM.transpose_fp32.sm100_ef090e4942.Numerics

noncomputable section
namespace DeepGEMM.transpose_fp32.sm100_ef090e4942.Numerics
set_option maxRecDepth 200000
set_option linter.unusedVariables false

private def d_0 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨2108199322709663, (-73)⟩ : Dy), (⟨1930114126015927, (-56)⟩ : Dy)⟩
private def bm_0 : IntBndMap := summaryBnds summary []
private def bm_1 : IntBndMap := bm_0.set Var.tid 0 ((summary.ntid : ℤ) - 1)
private def bm_2 : IntBndMap := bm_0.set (Var.tid) 0 511
private def bm_3 : IntBndMap := bm_2.set (Var.partIndex 33 0) 0 0
private def bm_4 : IntBndMap := bm_2.set (Var.partIndex 33 0) 1 1
private def bm_5 : IntBndMap := bm_2.set (Var.partIndex 33 0) 2 2
private def bm_6 : IntBndMap := bm_2.set (Var.partIndex 33 0) 3 3
private def fs_0 : List AffForm := []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def checks : CheckTree :=
  CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (
  CheckTree.leaf ((bm_1.find (Var.tid) == some (0, 511)))) (
  CheckTree.leaf ((fs_0.all AffForm.noLocal)))) (CheckTree.node (
  CheckTree.leaf ((bm_0.find (Var.iter 0) == none))) (
  CheckTree.leaf (checkLeafRange ({ num := 1, den := 4480000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 3, den := 112, den_nz := by decide, reduced := by decide } : ℚ) d_0)))) (CheckTree.node (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (t_8))) (
  CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0))))) (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (t_9))) (
  CheckTree.leaf ((d_0.rel.nonneg && d_0.abs.nonneg)))))) (CheckTree.node (CheckTree.node (CheckTree.node (
  CheckTree.leaf (checkSelpHull d_0 d_0 d_0)) (
  CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.tid))))) (CheckTree.node (
  CheckTree.leaf (WriteDyEst.Fits (WriteDyEst.one .fp32 d_0 none) (none))) (
  CheckTree.leaf (SymTerm.noRounding (t_20))))) (CheckTree.node (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (t_21))) (
  CheckTree.leaf (SymTerm.noRounding (t_32)))) (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (t_33))) (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (t_44))) (
  CheckTree.leaf (SymTerm.noRounding (t_45)))))))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checks_ok : checks.allTrue = true := by decide

private theorem exactDag_noR_ok : checkExactDagNoRounding exactF1 exactF2 exactF3 = true := by decide


private theorem nr_0_ok : ((dagTerm exactDag 58)).noRounding = true := (decodeExactDag_noRounding exactDag_noR_ok 58)
private theorem nr_1_ok : ((dagTerm exactDag 97)).noRounding = true := (decodeExactDag_noRounding exactDag_noR_ok 97)
private theorem nr_2_ok : ((dagTerm exactDag 136)).noRounding = true := (decodeExactDag_noRounding exactDag_noR_ok 136)
private theorem nr_3_ok : ((dagTerm exactDag 175)).noRounding = true := (decodeExactDag_noRounding exactDag_noR_ok 175)

private theorem fdef_dy_0_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [0]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [0]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [0]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [0]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [0] rfl
  have hbm : IntBndsHold bm_3 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [0]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 0 (Var.partIndex 33 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [0]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have htid : ThreadIn summary.ntid (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [0]) := ⟨tv, by simp [envAtIndices, envAt, List.lookup]; rfl, by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [0]) M0 .fp32 (t_49) := rule_dy_familyReadOf_initCell (ρ := { lo := ({ num := 1, den := 4480000, den_nz := by decide, reduced := by decide } : ℚ), hi := ({ num := 3, den := 112, den_nz := by decide, reduced := by decide } : ℚ), negInf := false }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) rfl rfl rfl rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))
  exact h_0

private theorem fdef_dy_1_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [1]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [1]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [1]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [1]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [1] rfl
  have hbm : IntBndsHold bm_4 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [1]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 1 (Var.partIndex 33 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [1]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have htid : ThreadIn summary.ntid (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [1]) := ⟨tv, by simp [envAtIndices, envAt, List.lookup]; rfl, by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [1]) M0 .fp32 (t_49) := rule_dy_familyReadOf_initCell (ρ := { lo := ({ num := 1, den := 4480000, den_nz := by decide, reduced := by decide } : ℚ), hi := ({ num := 3, den := 112, den_nz := by decide, reduced := by decide } : ℚ), negInf := false }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) rfl rfl rfl rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))
  exact h_0

private theorem fdef_dy_2_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [2]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [2]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [2]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [2]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [2] rfl
  have hbm : IntBndsHold bm_5 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [2]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 2 (Var.partIndex 33 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [2]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have htid : ThreadIn summary.ntid (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [2]) := ⟨tv, by simp [envAtIndices, envAt, List.lookup]; rfl, by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [2]) M0 .fp32 (t_49) := rule_dy_familyReadOf_initCell (ρ := { lo := ({ num := 1, den := 4480000, den_nz := by decide, reduced := by decide } : ℚ), hi := ({ num := 3, den := 112, den_nz := by decide, reduced := by decide } : ℚ), negInf := false }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) rfl rfl rfl rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))
  exact h_0

private theorem fdef_dy_3_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [3]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [3]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [3]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [3]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [3] rfl
  have hbm : IntBndsHold bm_6 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [3]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 3 (Var.partIndex 33 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [3]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have htid : ThreadIn summary.ntid (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [3]) := ⟨tv, by simp [envAtIndices, envAt, List.lookup]; rfl, by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 33 0] [3]) M0 .fp32 (t_49) := rule_dy_familyReadOf_initCell (ρ := { lo := ({ num := 1, den := 4480000, den_nz := by decide, reduced := by decide } : ℚ), hi := ({ num := 3, den := 112, den_nz := by decide, reduced := by decide } : ℚ), negInf := false }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.head _)) (List.Mem.head _) rfl rfl rfl rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))
  exact h_0

private theorem rdef_dy_0_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 rd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_0.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_0.reads (envAt env0 rd_0.depth tv kv) M0 := hdreads.1 _ (List.Mem.head _) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_0.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_0.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_0.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have htid : ThreadIn summary.ntid (envAt env0 rd_0.depth tv kv) := ⟨tv, by simp [envAt], by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_10) := by
    refine rule_dy_familyReadOf_dynIdx_bounded hruns hagree (List.Mem.head _) rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (Pi := fun iv => (0 : ℤ) ≤ iv ∧ iv ≤ (3 : ℤ)) (fun tv htv => by have h := evalVal_ibin_and_const_bound (by decide) (by decide) htv; omega) (fun _ _ => trivial) (fun iv hiv => by have h := eval_ibin_and_const_bound (by decide) (by decide) hiv; omega) (fun tv kv iv ht _ hi => ?_)
    have hiv : iv = (0 : ℤ) ∨ iv = (1 : ℤ) ∨ iv = (2 : ℤ) ∨ iv = (3 : ℤ) := by omega
    rcases hiv with rfl | rfl | rfl | rfl
    · exact (fdef_dy_0_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_1_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_2_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_3_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
  have h_1 : d_0.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_11) := rule_dyOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))
  have hzp_1 : ZeroPres unspecified (envAt env0 rd_0.depth tv kv) M0 (t_11) := zeroPres_opaque rfl
  have h_2 : d_0.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_12) := rule_selpExact nr_0_ok (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) h_0 h_1
  exact h_2

private theorem rdef_dy_1_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAt env0 rd_1.depth tv kv) M0 .fp32 rd_1.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_1.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_1.reads (envAt env0 rd_1.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.head _)) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_1.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_1.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_1.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have htid : ThreadIn summary.ntid (envAt env0 rd_1.depth tv kv) := ⟨tv, by simp [envAt], by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAt env0 rd_1.depth tv kv) M0 .fp32 (t_22) := by
    refine rule_dy_familyReadOf_dynIdx_bounded hruns hagree (List.Mem.head _) rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (Pi := fun iv => (0 : ℤ) ≤ iv ∧ iv ≤ (3 : ℤ)) (fun tv htv => by have h := evalVal_ibin_and_const_bound (by decide) (by decide) htv; omega) (fun _ _ => trivial) (fun iv hiv => by have h := eval_ibin_and_const_bound (by decide) (by decide) hiv; omega) (fun tv kv iv ht _ hi => ?_)
    have hiv : iv = (0 : ℤ) ∨ iv = (1 : ℤ) ∨ iv = (2 : ℤ) ∨ iv = (3 : ℤ) := by omega
    rcases hiv with rfl | rfl | rfl | rfl
    · exact (fdef_dy_0_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_1_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_2_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_3_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
  have h_1 : d_0.Holds unspecified (envAt env0 rd_1.depth tv kv) M0 .fp32 (t_23) := rule_dyOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))
  have hzp_1 : ZeroPres unspecified (envAt env0 rd_1.depth tv kv) M0 (t_23) := zeroPres_opaque rfl
  have h_2 : d_0.Holds unspecified (envAt env0 rd_1.depth tv kv) M0 .fp32 (t_24) := rule_selpExact nr_1_ok (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) h_0 h_1
  exact h_2

private theorem rdef_dy_2_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAt env0 rd_2.depth tv kv) M0 .fp32 rd_2.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_2.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_2.reads (envAt env0 rd_2.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_2.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_2.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_2.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have htid : ThreadIn summary.ntid (envAt env0 rd_2.depth tv kv) := ⟨tv, by simp [envAt], by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAt env0 rd_2.depth tv kv) M0 .fp32 (t_34) := by
    refine rule_dy_familyReadOf_dynIdx_bounded hruns hagree (List.Mem.head _) rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (Pi := fun iv => (0 : ℤ) ≤ iv ∧ iv ≤ (3 : ℤ)) (fun tv htv => by have h := evalVal_ibin_and_const_bound (by decide) (by decide) htv; omega) (fun _ _ => trivial) (fun iv hiv => by have h := eval_ibin_and_const_bound (by decide) (by decide) hiv; omega) (fun tv kv iv ht _ hi => ?_)
    have hiv : iv = (0 : ℤ) ∨ iv = (1 : ℤ) ∨ iv = (2 : ℤ) ∨ iv = (3 : ℤ) := by omega
    rcases hiv with rfl | rfl | rfl | rfl
    · exact (fdef_dy_0_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_1_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_2_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_3_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
  have h_1 : d_0.Holds unspecified (envAt env0 rd_2.depth tv kv) M0 .fp32 (t_35) := rule_dyOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))
  have hzp_1 : ZeroPres unspecified (envAt env0 rd_2.depth tv kv) M0 (t_35) := zeroPres_opaque rfl
  have h_2 : d_0.Holds unspecified (envAt env0 rd_2.depth tv kv) M0 .fp32 (t_36) := rule_selpExact nr_2_ok (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) h_0 h_1
  exact h_2

private theorem rdef_dy_3_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (511 : ℤ)) :
    d_0.Holds unspecified (envAt env0 rd_3.depth tv kv) M0 .fp32 rd_3.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_3.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_3.reads (envAt env0 rd_3.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_3.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_3.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_3.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have htid : ThreadIn summary.ntid (envAt env0 rd_3.depth tv kv) := ⟨tv, by simp [envAt], by omega, by have : (summary.ntid : ℤ) = 512 := rfl; omega⟩
  have _ := htid
  have h_0 : d_0.Holds unspecified (envAt env0 rd_3.depth tv kv) M0 .fp32 (t_46) := by
    refine rule_dy_familyReadOf_dynIdx_bounded hruns hagree (List.Mem.head _) rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (Pi := fun iv => (0 : ℤ) ≤ iv ∧ iv ≤ (3 : ℤ)) (fun tv htv => by have h := evalVal_ibin_and_const_bound (by decide) (by decide) htv; omega) (fun _ _ => trivial) (fun iv hiv => by have h := eval_ibin_and_const_bound (by decide) (by decide) hiv; omega) (fun tv kv iv ht _ hi => ?_)
    have hiv : iv = (0 : ℤ) ∨ iv = (1 : ℤ) ∨ iv = (2 : ℤ) ∨ iv = (3 : ℤ) := by omega
    rcases hiv with rfl | rfl | rfl | rfl
    · exact (fdef_dy_0_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_1_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_2_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
    · exact (fdef_dy_3_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
  have h_1 : d_0.Holds unspecified (envAt env0 rd_3.depth tv kv) M0 .fp32 (t_47) := rule_dyOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))
  have hzp_1 : ZeroPres unspecified (envAt env0 rd_3.depth tv kv) M0 (t_47) := zeroPres_opaque rfl
  have h_2 : d_0.Holds unspecified (envAt env0 rd_3.depth tv kv) M0 .fp32 (t_48) := rule_selpExact nr_3_ok (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) h_0 h_1
  exact h_2

private theorem write_0_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_0 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0)
    (hguard : w_0.guard.evalVal env M0 = some (.int 1)) :
    (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 w_0.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hguard; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_0.Holds unspecified env M0 .fp32 (t_53) := rule_dy_readOf_bounded hruns hagree (List.Mem.head _) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 511 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => (rdef_dy_0_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)) (AffFactsHold_nil env M0) tv kv ht.1 ht.2))
  have hw_0 : (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 (t_53) := ⟨h_0, trivial⟩
  exact hw_0

private theorem write_1_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_1 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0)
    (hguard : w_1.guard.evalVal env M0 = some (.int 1)) :
    (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 w_1.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hguard; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_0.Holds unspecified env M0 .fp32 (t_55) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.head _)) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 511 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => (rdef_dy_1_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)) (AffFactsHold_nil env M0) tv kv ht.1 ht.2))
  have hw_0 : (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 (t_55) := ⟨h_0, trivial⟩
  exact hw_0

private theorem write_2_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_2 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0)
    (hguard : w_2.guard.evalVal env M0 = some (.int 1)) :
    (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 w_2.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hguard; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_0.Holds unspecified env M0 .fp32 (t_57) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 511 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => (rdef_dy_2_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)) (AffFactsHold_nil env M0) tv kv ht.1 ht.2))
  have hw_0 : (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 (t_57) := ⟨h_0, trivial⟩
  exact hw_0

private theorem write_3_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_3 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0)
    (hguard : w_3.guard.evalVal env M0 = some (.int 1)) :
    (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 w_3.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hguard; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_0.Holds unspecified env M0 .fp32 (t_58) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (511 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 511 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => (rdef_dy_3_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)) (AffFactsHold_nil env M0) tv kv ht.1 ht.2))
  have hw_0 : (WriteDyEst.one .fp32 d_0 none).Holds unspecified env M0 (t_58) := ⟨h_0, trivial⟩
  exact hw_0

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨[(WriteDyEst.one .fp32 d_0 none)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨(WriteDyEst.one .fp32 d_0 none), List.Mem.head _, write_0_holds hisa hreads hparams htid hruns hdreads hguard⟩⟩
  · exact ⟨[(WriteDyEst.one .fp32 d_0 none)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨(WriteDyEst.one .fp32 d_0 none), List.Mem.head _, write_1_holds hisa hreads hparams htid hruns hdreads hguard⟩⟩
  · exact ⟨[(WriteDyEst.one .fp32 d_0 none)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨(WriteDyEst.one .fp32 d_0 none), List.Mem.head _, write_2_holds hisa hreads hparams htid hruns hdreads hguard⟩⟩
  · exact ⟨[(WriteDyEst.one .fp32 d_0 none)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨(WriteDyEst.one .fp32 d_0 none), List.Mem.head _, write_3_holds hisa hreads hparams htid hruns hdreads hguard⟩⟩

#print axioms write_fits

end DeepGEMM.transpose_fp32.sm100_ef090e4942.Numerics
