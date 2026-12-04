import Reconstruct.Numerics.InfReplay
import FA4.FlashAttentionBackwardPostprocess.sm100_13e7177d96.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `kernel_cutlass_kernel_flash_attncuteflash_bwd_po` (sm100, `sm100_13e7177d96`).

All floating-point error propagation & tolerance inequalities are verified strictly inside
Lean's kernel via ONE balanced `CheckTree` (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.Numerics

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.Numerics

private def d_0 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨1, 0⟩ : Dy)⟩
private def d_1 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨(-27), 16⟩ : Dy), (⟨27, 16⟩ : Dy)⟩
private def d_2 : DyEst := ⟨(⟨1, (-24)⟩ : Dy), (⟨33554433, (-173)⟩ : Dy), (⟨(-27), 16⟩ : Dy), (⟨27, 16⟩ : Dy)⟩
private def d_3 : DyEst := ⟨(⟨16777473, (-32)⟩ : Dy), (⟨564058105381121, (-181)⟩ : Dy), (⟨(-27), 16⟩ : Dy), (⟨27, 16⟩ : Dy)⟩
private def m_0 : MagDyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨1, 0⟩ : Dy)⟩
private def m_1 : MagDyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨27, 16⟩ : Dy)⟩
private def m_2 : MagDyEst := ⟨(⟨1, (-24)⟩ : Dy), (⟨33554433, (-173)⟩ : Dy), (⟨27, 16⟩ : Dy)⟩
private def m_3 : MagDyEst := ⟨(⟨16777473, (-32)⟩ : Dy), (⟨564058105381121, (-181)⟩ : Dy), (⟨27, 16⟩ : Dy)⟩
private def bm_0 : IntBndMap := summaryBnds summary []
private def bm_1 : IntBndMap := bm_0.set Var.tid 0 ((summary.ntid : ℤ) - 1)
private def fs_0 : List AffForm := []

set_option maxRecDepth 200000 in
private def checks : CheckTree :=
  CheckTree.node (CheckTree.node (CheckTree.node (
  CheckTree.leaf (checkLeafRange 0 1 d_0)) (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (t_24))) (
  CheckTree.leaf (checkLeafRange (-1769472 : ℚ) 1769472 d_1)))) (CheckTree.node (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.tid)))) (
  CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0))))) (CheckTree.node (
  CheckTree.leaf (SymTerm.noRounding (t_17))) (
  CheckTree.leaf (checkFbinArith .fp32 FBin.mul false false d_0 d_1 d_2))))) (CheckTree.node (CheckTree.node (CheckTree.node (
  CheckTree.leaf (checkMagOfDyEst d_0 m_0)) (
  CheckTree.leaf (checkMagOfDyEst d_1 m_1))) (CheckTree.node (
  CheckTree.leaf (checkMagFbin .fp32 FBin.mul false m_0 m_1 m_2)) (
  CheckTree.leaf (checkFit .bf16 false d_2.rel d_2.abs d_2.lo d_2.hi d_3)))) (CheckTree.node (CheckTree.node (
  CheckTree.leaf (checkMagCvt .bf16 m_2 m_3)) (
  CheckTree.leaf (WriteDyEst.nonnegB (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))))) (CheckTree.node (
  CheckTree.leaf (checkWriteWeaken (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))) (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))))) (
  CheckTree.leaf (WriteDyEst.Fits (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))) (some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ))))))))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem checks_ok : checks.allTrue = true := by decide

private theorem fam_2_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hreads : summary.ReadsWithinList fd_2.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.one .fp32 d_1 none) (WriteDyEst.one .fp32 d_1 none)).Holds unspecified env M0 fd_2.body := by
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env0 := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)
  have hbm_fam : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil env)
  have hfs_0 : AffFactsHold fs_0 env0 M0 := AffFactsHold_nil env0 M0
  have hfs_fam : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_fam; have _ := hfs_0; have _ := hfs_fam
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.one .fp32 d_1 none) (WriteDyEst.one .fp32 d_1 none)).Holds unspecified env M0 (t_25) := rule_writeHalves_initCell64_fp32 (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))
  exact hw_0

private theorem fam_1_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hreads : summary.ReadsWithinList fd_1.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 fd_1.body := by
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env0 := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)
  have hbm_fam : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil env)
  have hfs_0 : AffFactsHold fs_0 env0 M0 := AffFactsHold_nil env0 M0
  have hfs_fam : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_fam; have _ := hfs_0; have _ := hfs_fam
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 88 (Width.w32))) := rule_leafParam_agree (lo := 0) (hi := 1) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (t_19) := ((rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) rfl (fun tv kv isv his => fam_2_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))).2).1
  have h_2 : d_2.Holds unspecified env M0 .fp32 (t_20) := rule_fbinArith rfl rfl rfl rfl rfl rfl (fun h => Bool.noConfusion h) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) h_0 h_1
  have h_3 : d_1.Holds unspecified env M0 .fp32 (t_21) := ((rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) rfl (fun tv kv isv his => fam_2_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))).1).1
  have h_4 : d_2.Holds unspecified env M0 .fp32 (t_22) := rule_fbinArith rfl rfl rfl rfl rfl rfl (fun h => Bool.noConfusion h) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))) h_0 h_3
  have hm_0 : m_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 88 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) h_0
  have hm_1 : m_1.Holds unspecified env M0 .fp32 (t_19) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) h_1
  have hm_2 : m_2.Holds unspecified env M0 .fp32 (t_20) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) hm_0 hm_1
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_21) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) h_3
  have hm_4 : m_2.Holds unspecified env M0 .fp32 (t_22) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) hm_0 hm_3
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_23) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) h_2 h_4 hm_2 hm_4
  exact hw_0

private theorem fam_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hreads : summary.ReadsWithinList fd_0.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 fd_0.body := by
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env0 := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)
  have hbm_fam : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil env)
  have hfs_0 : AffFactsHold fs_0 env0 M0 := AffFactsHold_nil env0 M0
  have hfs_fam : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_fam; have _ := hfs_0; have _ := hfs_fam
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_14) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl rfl (fun tv kv isv his => fam_1_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.head _)) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_15) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_16) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) hw_0 hw_1
  exact hw_2

private theorem fam_3_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hreads : summary.ReadsWithinList fd_3.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 fd_3.body := by
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env0 := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)
  have hbm_fam : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil env)
  have hfs_0 : AffFactsHold fs_0 env0 M0 := AffFactsHold_nil env0 M0
  have hfs_fam : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_fam; have _ := hfs_0; have _ := hfs_fam
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_39) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl rfl (fun tv kv isv his => fam_1_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.head _)) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_40) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_41) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))) hw_0 hw_1
  exact hw_2

private theorem write_0_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_0 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_0.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_46) := rule_familyReadOf_write_agree hruns hagree (List.Mem.head _) rfl rfl rfl rfl (fun tv kv isv his => fam_0_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.head _) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_1_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_1 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_1.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_48) := rule_familyReadOf_write_agree hruns hagree (List.Mem.head _) rfl rfl rfl rfl (fun tv kv isv his => fam_0_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.head _) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_2_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_2 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_2.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_50) := rule_familyReadOf_write_agree hruns hagree (List.Mem.head _) rfl rfl rfl rfl (fun tv kv isv his => fam_0_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.head _) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_3_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_3 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_3.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_52) := rule_familyReadOf_write_agree hruns hagree (List.Mem.head _) rfl rfl rfl rfl (fun tv kv isv his => fam_0_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.head _) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_4_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_4 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_4.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_54) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_5_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_5 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_5.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_55) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_6_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_6 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_6.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_56) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_7_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_7 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_7.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_57) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_8_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_8 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_8.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_59) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_9_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_9 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_9.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_60) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_10_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_10 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_10.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_61) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_11_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_11 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_11.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_62) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_12_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_12 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_12.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_64) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_13_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_13 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_13.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_65) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_14_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_14 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_14.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_66) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_15_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_15 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_15.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_67) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_16_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_16 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_16.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_69) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_17_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_17 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_17.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_70) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_18_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_18 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_18.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_71) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_19_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_19 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_19.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_72) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_20_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_20 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_20.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_75) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_21_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_21 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_21.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_76) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_22_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_22 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_22.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_77) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_23_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_23 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_23.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_78) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_24_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_24 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_24.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_81) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_25_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_25 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_25.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_82) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_26_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_26 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_26.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_83) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_27_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_27 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_27.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_84) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_28_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_28 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_28.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_87) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_29_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_29 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_29.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_88) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_30_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_30 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_30.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_89) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_31_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_31 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_31.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_90) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_32_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_32 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_32.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_93) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_33_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_33 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_33.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_94) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_34_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_34 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_34.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_95) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_35_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_35 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_35.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_96) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_36_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_36 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_36.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_99) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_37_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_37 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_37.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_100) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_38_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_38 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_38.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_101) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_39_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_39 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_39.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_102) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_40_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_40 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_40.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_105) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_41_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_41 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_41.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_106) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_42_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_42 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_42.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_107) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_43_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_43 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_43.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_108) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_44_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_44 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_44.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_111) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_45_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_45 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_45.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_112) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_46_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_46 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_46.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_113) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_47_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_47 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_47.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_114) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_48_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_48 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_48.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_117) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_49_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_49 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_49.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_118) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_50_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_50 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_50.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_119) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_51_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_51 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_51.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_120) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_52_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_52 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_52.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_123) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_53_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_53 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_53.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_124) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_54_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_54 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_54.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_125) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_55_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_55 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_55.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_126) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_56_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_56 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_56.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_129) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_57_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_57 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_57.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_130) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_58_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_58 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_58.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_131) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_59_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_59 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_59.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_132) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_60_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_60 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_60.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_135) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_61_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_61 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_61.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_136) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_62_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_62 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_62.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_137) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_63_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_63 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 w_63.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))).Holds unspecified env M0 (t_138) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hisa hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_0_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_1_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_2_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_3_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_4_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_5_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_6_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_7_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_8_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_9_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_10_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_11_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_12_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_13_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_14_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_15_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_16_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_17_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_18_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_19_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_20_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_21_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_22_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_23_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_24_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_25_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_26_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_27_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_28_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_29_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_30_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_31_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_32_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_33_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_34_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_35_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_36_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_37_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_38_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_39_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_40_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_41_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_42_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_43_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_44_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_45_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_46_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_47_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_48_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_49_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_50_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_51_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_52_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_53_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_54_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_55_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_56_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_57_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_58_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_59_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_60_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_61_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_62_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_3, d_3) (some (m_3, m_3))), List.Mem.head _, write_63_holds hisa hreads hparams htid hruns hdreads⟩⟩

#print axioms write_fits

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_po.sm100_13e7177d96.Numerics
