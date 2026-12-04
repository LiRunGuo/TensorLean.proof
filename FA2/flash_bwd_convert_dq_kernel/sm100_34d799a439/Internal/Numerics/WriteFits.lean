import Reconstruct.Numerics.Replay
import FA2.flash_bwd_convert_dq_kernel.sm100_34d799a439.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `flash_bwd_convert_dq_kernel` (sm100, `sm100_34d799a439`).

All floating-point error propagation & tolerance inequalities are verified strictly inside
Lean's kernel via ONE balanced `CheckTree` (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open FA_2.flash_bwd_convert_dq_kernel.sm100_34d799a439.Numerics

namespace FA_2.flash_bwd_convert_dq_kernel.sm100_34d799a439.Numerics

private def d_0 : DyEst := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, (-149)⟩, ⟨25, 1⟩⟩
private def d_1 : DyEst := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
private def d_2 : DyEst := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨(-27), 16⟩, ⟨27, 16⟩⟩
private def d_3 : DyEst := ⟨⟨0, 0⟩, ⟨4041133333522561, (-41)⟩, ⟨(-891), 18⟩, ⟨891, 18⟩⟩
private def d_4 : DyEst := ⟨⟨1, (-24)⟩, ⟨789283901248609, (-33)⟩, ⟨(-22275), 19⟩, ⟨22275, 19⟩⟩
private def d_5 : DyEst := ⟨⟨16777473, (-32)⟩, ⟨1584734082975723, (-34)⟩, ⟨(-22275), 19⟩, ⟨22275, 19⟩⟩
private def m_0 : MagDyEst := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨27, 16⟩⟩
private def m_1 : MagDyEst := ⟨⟨35433618595, (-52)⟩, ⟨3483280519309993, (-169)⟩, ⟨891, 18⟩⟩
private def m_2 : MagDyEst := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨25, 1⟩⟩
private def m_3 : MagDyEst := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
private def m_4 : MagDyEst := ⟨⟨2339769952698909, (-68)⟩, ⟨3919023570318391, (-150)⟩, ⟨22275, 19⟩⟩
private def m_5 : MagDyEst := ⟨⟨2256387527902195, (-59)⟩, ⟨3934332256402605, (-150)⟩, ⟨22275, 19⟩⟩

set_option maxRecDepth 200000 in
private def checks : CheckTree :=
  CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkLeafRange ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ) 50 d_0)) (CheckTree.node (CheckTree.leaf (checkConst .fp32 0 d_1)) (CheckTree.leaf (checkLeafRange (-1769472 : ℚ) 1769472 d_2)))) (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_2 m_0)) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_12.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf (checkSumFoldFp32 true 132 m_0 d_3 m_1))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkSelpHull d_1 d_3 d_3)) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 FBin.mul true false d_0 d_3 d_4)) (CheckTree.leaf ((intBounds summary (fold_13.trips.getD .unknown) == some (1, 132)))))) (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_0 m_2)) (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_1 m_3)) (CheckTree.leaf (checkMagSelpHull m_3 m_1 m_1)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagFbin .fp32 FBin.mul true m_2 m_1 m_4)) (CheckTree.node (CheckTree.leaf (checkFit .bf16 false d_4.rel d_4.abs d_4.lo d_4.hi d_5)) (CheckTree.leaf (checkMagCvt .bf16 m_4 m_5)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_14.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_15.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf (checkWriteWeaken (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_20.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_21.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_22.trips.getD .unknown) == some (1, 132)))))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_23.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf (WriteDyEst.nonnegB (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))) (CheckTree.leaf (WriteDyEst.Fits (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))) (some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ)))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_28.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_29.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_30.trips.getD .unknown) == some (1, 132)))))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_31.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_16.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_17.trips.getD .unknown) == some (1, 132))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_18.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_19.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_0.trips.getD .unknown) == some (1, 132)))))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_1.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_2.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_3.trips.getD .unknown) == some (1, 132)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_24.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_25.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_26.trips.getD .unknown) == some (1, 132)))))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_27.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_8.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_9.trips.getD .unknown) == some (1, 132))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_10.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_11.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_4.trips.getD .unknown) == some (1, 132)))))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_5.trips.getD .unknown) == some (1, 132)))) (CheckTree.node (CheckTree.leaf ((intBounds summary (fold_6.trips.getD .unknown) == some (1, 132)))) (CheckTree.leaf ((intBounds summary (fold_7.trips.getD .unknown) == some (1, 132)))))))))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem checks_ok : checks.allTrue = true := by decide

private theorem fold_12_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 311) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 311) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_12.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_412) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_412) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_13_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 312) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 312) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_13.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_414) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_414) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_14_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 309) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 309) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_14.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_415) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_415) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_15_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 310) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 310) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_15.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_416) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_416) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_20_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 303) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 303) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_20.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_424) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_424) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_21_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 304) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 304) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_21.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_426) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_426) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_22_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 301) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 301) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_22.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_428) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_428) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_23_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 302) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 302) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_23.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_430) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_430) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_28_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 295) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 295) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_28.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_440) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_440) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_29_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 296) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 296) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_29.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_442) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_442) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_30_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 293) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 293) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_30.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_444) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_444) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_31_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 294) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 294) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_31.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_446) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_446) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_16_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 287) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 287) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_16.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_417) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_417) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_17_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 288) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 288) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_17.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_418) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_418) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_18_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 285) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 285) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_18.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_420) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_420) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_19_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 286) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 286) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_19.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_422) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_422) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 307) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 307) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.head _) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_0.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.head _) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_389) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_389) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_1_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 308) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 308) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_1.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.head _)) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_390) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_390) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_2_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 305) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 305) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_2.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_393) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_393) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_3_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 306) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 306) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_3.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_394) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_394) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_24_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 299) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 299) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_24.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_432) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_432) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_25_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 300) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 300) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_25.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_434) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_434) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_26_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 297) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 297) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_26.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_436) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_436) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_27_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 298) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 298) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_27.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_438) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_438) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_8_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 291) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 291) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_8.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_404) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_404) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_9_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 292) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 292) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_9.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_406) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_406) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_10_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 289) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 289) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_10.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_408) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_408) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_11_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 290) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 290) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_11.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_410) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_410) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_4_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 283) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 283) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_4.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_396) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_396) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_5_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 284) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 284) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_5.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_398) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_398) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_6_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 281) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 281) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_6.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_400) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_400) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fold_7_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hagree : EnvGlobalAgree env0 env)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true) :
    d_3.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 282) tArg (t_57)) ∧
    m_1.Holds unspecified env M0 .fp32 (.app2 (.carried 111 3 282) tArg (t_57)) := by
  refine rule_sumFold_fp32 hparams hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) rfl rfl rfl rfl (termLeft := true) rfl rfl htNoR rfl rfl (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (fun tv kv => ?_)
  have hagree' : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
  have hreads : summary.ReadsWithinList fold_7.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) tv kv
  have _ := hreads; have _ := hagree'
  have h_0 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_402) := rule_leafRead (ρ := { lo := (-1769472 : ℚ), hi := 1769472, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hm_0 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_402) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  exact hm_0

private theorem fam_1_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_1.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_1.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_58) := (fold_12_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_59) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_60) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_61) := (fold_13_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_62) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_63) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_65) := (fold_14_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_66) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_67) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_68) := (fold_15_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_69) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_70) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_58) := (fold_12_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_59) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_60) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_61) := (fold_13_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_62) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_63) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_65) := (fold_14_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_66) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_67) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_68) := (fold_15_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_69) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_70) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_64) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_71) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_72) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_2_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_2.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_2.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_73) := (fold_20_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_74) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_75) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_76) := (fold_21_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_77) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_78) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_80) := (fold_22_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_81) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_82) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_83) := (fold_23_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_84) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_85) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_73) := (fold_20_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_74) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_75) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_76) := (fold_21_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_77) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_78) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_80) := (fold_22_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_81) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_82) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_83) := (fold_23_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_84) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_85) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_79) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_86) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_87) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_0.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 fd_0.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_27) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl rfl (fun tv kv isv his => fam_1_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.head _)) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_28) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl rfl rfl (fun tv kv isv his => fam_2_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_29) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hw_3 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_30) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_1 hw_2
  have hw_4 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_31) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_3
  have hw_5 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_50) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl rfl (fun tv kv isv his => fam_1_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.head _)) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_6 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_51) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl rfl rfl (fun tv kv isv his => fam_2_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_7 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_52) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hw_8 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_53) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_6 hw_7
  have hw_9 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_54) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_5 hw_8
  have hw_10 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_55) := rule_writeHalves_pack64_pair rfl rfl hw_4 hw_9
  exact hw_10

private theorem fam_4_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_4.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_4.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_137) := (fold_28_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_138) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_139) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_140) := (fold_29_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_141) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_142) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_144) := (fold_30_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_145) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_146) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_147) := (fold_31_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_148) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_149) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_137) := (fold_28_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_138) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_139) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_140) := (fold_29_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_141) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_142) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_144) := (fold_30_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_145) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_146) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_147) := (fold_31_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_148) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_149) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_143) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_150) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_151) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_5_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_5.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_5.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_152) := (fold_16_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_153) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_154) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_155) := (fold_17_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_156) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_157) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_159) := (fold_18_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_160) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_161) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_162) := (fold_19_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_163) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_164) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_152) := (fold_16_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_153) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_154) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_155) := (fold_17_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_156) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_157) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_159) := (fold_18_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_160) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_161) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_162) := (fold_19_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_163) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_164) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_158) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_165) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_166) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_3_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_3.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 fd_3.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_107) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) rfl rfl rfl rfl (fun tv kv isv his => fam_4_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_108) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) rfl rfl rfl rfl (fun tv kv isv his => fam_5_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_109) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hw_3 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_110) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_1 hw_2
  have hw_4 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_111) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_3
  have hw_5 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_131) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) rfl rfl rfl rfl (fun tv kv isv his => fam_4_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_6 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_132) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) rfl rfl rfl rfl (fun tv kv isv his => fam_5_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_7 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_133) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hw_8 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_134) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_6 hw_7
  have hw_9 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_135) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_5 hw_8
  have hw_10 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_136) := rule_writeHalves_pack64_pair rfl rfl hw_4 hw_9
  exact hw_10

private theorem fam_7_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_7.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_7.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_316) := (fold_0_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_317) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_318) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_319) := (fold_1_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_320) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_321) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_323) := (fold_2_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_324) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_325) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_326) := (fold_3_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_327) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_328) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_316) := (fold_0_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_317) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_318) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_319) := (fold_1_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_320) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_321) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_323) := (fold_2_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_324) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_325) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_326) := (fold_3_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_327) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_328) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_322) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_329) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_330) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_8_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_8.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_8.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_331) := (fold_24_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_332) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_333) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_334) := (fold_25_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_335) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_336) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_338) := (fold_26_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_339) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_340) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_341) := (fold_27_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_342) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_343) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_331) := (fold_24_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_332) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_333) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_334) := (fold_25_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_335) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_336) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_338) := (fold_26_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_339) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_340) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_341) := (fold_27_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_342) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_343) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_337) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_344) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_345) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_9_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_9.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_9.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_346) := (fold_8_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_347) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_348) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_349) := (fold_9_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_350) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_351) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_353) := (fold_10_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_354) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_355) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_356) := (fold_11_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_357) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_358) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_346) := (fold_8_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_347) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_348) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_349) := (fold_9_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_350) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_351) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_353) := (fold_10_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_354) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_355) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_356) := (fold_11_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_357) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_358) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_352) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_359) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_360) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_10_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_10.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 fd_10.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have h_0 : d_0.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_leafParam_agree (lo := ({ num := 1, den := 713623846352979940529142984724747568191373312, den_nz := by decide, reduced := by decide } : ℚ)) (hi := 50) hparams hagree rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))
  have h_1 : d_1.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have h_2 : d_3.Holds unspecified env M0 .fp32 (t_361) := (fold_4_holds hparams hruns hdreads hagree rfl).1
  have h_3 : d_3.Holds unspecified env M0 .fp32 (t_362) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_2
  have h_4 : d_4.Holds unspecified env M0 .fp32 (t_363) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_3
  have h_5 : d_3.Holds unspecified env M0 .fp32 (t_364) := (fold_5_holds hparams hruns hdreads hagree rfl).1
  have h_6 : d_3.Holds unspecified env M0 .fp32 (t_365) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_5
  have h_7 : d_4.Holds unspecified env M0 .fp32 (t_366) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_6
  have h_8 : d_3.Holds unspecified env M0 .fp32 (t_368) := (fold_6_holds hparams hruns hdreads hagree rfl).1
  have h_9 : d_3.Holds unspecified env M0 .fp32 (t_369) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_8
  have h_10 : d_4.Holds unspecified env M0 .fp32 (t_370) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_9
  have h_11 : d_3.Holds unspecified env M0 .fp32 (t_371) := (fold_7_holds hparams hruns hdreads hagree rfl).1
  have h_12 : d_3.Holds unspecified env M0 .fp32 (t_372) := rule_selpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_1 h_11
  have h_13 : d_4.Holds unspecified env M0 .fp32 (t_373) := rule_fbinArith rfl rfl rfl rfl rfl rfl (by simp) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_0 h_12
  have hm_0 : m_2.Holds unspecified env M0 .fp32 (SymTerm.var (Var.param 384 (Width.w32))) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))) h_0
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) h_1
  have hm_2 : m_1.Holds unspecified env M0 .fp32 (t_361) := (fold_4_holds hparams hruns hdreads hagree rfl).2
  have hm_3 : m_1.Holds unspecified env M0 .fp32 (t_362) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_2
  have hm_4 : m_4.Holds unspecified env M0 .fp32 (t_363) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_3
  have hm_5 : m_1.Holds unspecified env M0 .fp32 (t_364) := (fold_5_holds hparams hruns hdreads hagree rfl).2
  have hm_6 : m_1.Holds unspecified env M0 .fp32 (t_365) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_5
  have hm_7 : m_4.Holds unspecified env M0 .fp32 (t_366) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_6
  have hm_8 : m_1.Holds unspecified env M0 .fp32 (t_368) := (fold_6_holds hparams hruns hdreads hagree rfl).2
  have hm_9 : m_1.Holds unspecified env M0 .fp32 (t_369) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_8
  have hm_10 : m_4.Holds unspecified env M0 .fp32 (t_370) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_9
  have hm_11 : m_1.Holds unspecified env M0 .fp32 (t_371) := (fold_7_holds hparams hruns hdreads hagree rfl).2
  have hm_12 : m_1.Holds unspecified env M0 .fp32 (t_372) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hm_1 hm_11
  have hm_13 : m_4.Holds unspecified env M0 .fp32 (t_373) := rule_magFbin rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))) hm_0 hm_12
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_367) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_4 h_7 hm_4 hm_7
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_374) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_10 h_13 hm_10 hm_13
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_375) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_1
  exact hw_2

private theorem fam_6_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hparams : summary.ParamsWithin env0 M0) (hruns : summary.DefsRun unspecified env0 M0)
    (hdreads : summary.DefsReadsWithin env0 M0) (hreads : summary.ReadsWithinList fd_6.reads env M0)
    (hagree : EnvGlobalAgree env0 env) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 fd_6.body := by
  have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hagree
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_227) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_7_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_1 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_229) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_8_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_2 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_230) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) rfl rfl rfl rfl (fun tv kv isv his => fam_4_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_3 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_231) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) rfl rfl rfl rfl (fun tv kv isv his => fam_5_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_4 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_232) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_9_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_5 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_233) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_10_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_6 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_234) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hw_7 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_235) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_5 hw_6
  have hw_8 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_236) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_4 hw_7
  have hw_9 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_237) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_3 hw_8
  have hw_10 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_238) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_2 hw_9
  have hw_11 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_239) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_1 hw_10
  have hw_12 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_240) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_0 hw_11
  have hw_13 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_301) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_7_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_14 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_303) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_8_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_15 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_304) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) rfl rfl rfl rfl (fun tv kv isv his => fam_4_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_16 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_305) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) rfl rfl rfl rfl (fun tv kv isv his => fam_5_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_17 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_306) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_9_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_18 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_307) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_10_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) tv kv isv his) ((EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl isv))
  have hw_19 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_308) := rule_writeOpaque rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hw_20 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_309) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_18 hw_19
  have hw_21 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_310) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_17 hw_20
  have hw_22 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_311) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_16 hw_21
  have hw_23 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_312) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_15 hw_22
  have hw_24 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_313) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_14 hw_23
  have hw_25 : (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))).Holds unspecified env M0 (t_314) := rule_writeSelp rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hw_13 hw_24
  have hw_26 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_315) := rule_writeHalves_pack64_pair rfl rfl hw_12 hw_25
  exact hw_26

private theorem write_0_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_0 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_0.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_454) := rule_familyReadOf_write_agree hruns hagree (List.Mem.head _) rfl rfl rfl rfl (fun tv kv isv his => fam_0_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.head _) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_1_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_1 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_1.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_456) := rule_familyReadOf_write_agree hruns hagree (List.Mem.head _) rfl rfl rfl rfl (fun tv kv isv his => fam_0_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.head _) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_2_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_2 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_2.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_459) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_3_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_3 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_3.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_460) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl rfl (fun tv kv isv his => fam_3_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_4_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_4 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_4.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_463) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_6_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_5_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_5 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_5.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_464) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_6_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_6_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_6 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_6.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_466) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_6_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

private theorem write_7_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hreads : summary.ReadsWithin w_7 env M0)
    (hparams : summary.ParamsWithin env M0)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 w_7.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hreads; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hagree
  have hw_0 : (WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))).Holds unspecified env M0 (t_467) := rule_familyReadOf_write_agree hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) rfl rfl rfl rfl (fun tv kv isv his => fam_6_holds hparams hruns hdreads (hdreads.2.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) tv kv isv his) ((EnvGlobalAgree.refl env).envAtIndices _ tv kv rfl isv))
  exact hw_0

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_0_holds hreads hparams hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_1_holds hreads hparams hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_2_holds hreads hparams hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_3_holds hreads hparams hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_4_holds hreads hparams hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_5_holds hreads hparams hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_6_holds hreads hparams hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified _ _ env M0 hreads hparams _ hruns hdreads _ => ⟨(WriteDyEst.halves PackTy.b64 (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5))) (WriteDyEst.pair FTy.bf16x2 (d_5, d_5) (some (m_5, m_5)))), List.Mem.head _, write_7_holds hreads hparams hruns hdreads⟩⟩

#print axioms write_fits

end FA_2.flash_bwd_convert_dq_kernel.sm100_34d799a439.Numerics
