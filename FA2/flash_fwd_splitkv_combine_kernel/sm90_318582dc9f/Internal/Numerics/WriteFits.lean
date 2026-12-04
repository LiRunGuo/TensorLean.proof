import Reconstruct.Numerics.InfReplay
import FA2.flash_fwd_splitkv_combine_kernel.sm90_318582dc9f.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `flash_fwd_splitkv_combine_kernel` (sm90, `318582dc9f`).

All floating-point error propagation & tolerance inequalities are verified strictly inside
Lean's kernel via ONE balanced `CheckTree` (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open FA_2.flash_fwd_splitkv_combine_kernel.«318582dc9f».Numerics

namespace FA_2.flash_fwd_splitkv_combine_kernel.«318582dc9f».Numerics

private def d_0 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨(-6671616655019213), (-37)⟩ : Dy), (⟨2307, 2⟩ : Dy)⟩
private def d_1 : DyEst := ⟨(⟨1, (-24)⟩ : Dy), (⟨888761984647175, (-69)⟩ : Dy), (⟨(-3335808327509607), (-36)⟩ : Dy), (⟨77421703705, (-23)⟩ : Dy)⟩
private def d_2 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy)⟩
private def d_3 : DyEst := ⟨(⟨3642584010851409, (-60)⟩ : Dy), (⟨1, (-124)⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨1, 0⟩ : Dy)⟩
private def d_4 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨(-3), 1⟩ : Dy), (⟨3, 1⟩ : Dy)⟩
private def d_5 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨2732144817932227, (-55)⟩ : Dy), (⟨(-3), 3⟩ : Dy), (⟨3, 3⟩ : Dy)⟩
private def d_6 : DyEst := ⟨(⟨1, (-8)⟩ : Dy), (⟨2742817258627275, (-55)⟩ : Dy), (⟨(-3), 3⟩ : Dy), (⟨3, 3⟩ : Dy)⟩
private def m_0 : MagDyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy)⟩
private def m_1 : MagDyEst := ⟨(⟨3642584010851409, (-60)⟩ : Dy), (⟨1, (-124)⟩ : Dy), (⟨1, 0⟩ : Dy)⟩
private def m_2 : MagDyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨3, 1⟩ : Dy)⟩
private def m_3 : MagDyEst := ⟨(⟨455357469655371, (-57)⟩ : Dy), (⟨2322391579867975, (-170)⟩ : Dy), (⟨3, 3⟩ : Dy)⟩
private def m_4 : MagDyEst := ⟨(⟨2040172326385049, (-58)⟩ : Dy), (⟨2331739272713753, (-170)⟩ : Dy), (⟨3, 3⟩ : Dy)⟩
private def i_0 : InfDyEst := ⟨none, true, false⟩
private def i_1 : InfDyEst := ⟨some d_0, true, false⟩
private def i_2 : InfDyEst := ⟨some d_1, false, true⟩
private def bm_0 : IntBndMap := summaryBnds summary []
private def bm_1 : IntBndMap := bm_0.set Var.tid 0 ((summary.ntid : ℤ) - 1)
private def bm_2 : IntBndMap := bm_1.set (Var.tid) 16 127
private def bm_3 : IntBndMap := bm_1.set (Var.tid) 0 15
private def bm_4 : IntBndMap := bm_0.set (Var.tid) 0 15
private def bm_5 : IntBndMap := bm_0.set (Var.tid) 0 127
private def bm_6 : IntBndMap := bm_5.set (Var.iter 0) 0 0
private def bm_7 : IntBndMap := bm_5.set (Var.iter 0) 0 3
private def fs_0 : List AffForm := []
private def fs_1 : List AffForm := tripLtFact bm_7 fs_0 36 0 (t_70) :: fs_0
private def lse_0_bases : List SymTerm := [t_34]
private def lse_0_mKeys : List (ℕ × ℕ) := [(0, 0), (2, 0), (1, 0), (3, 0)]
private def lse_0_sKeys : List (ℕ × ℕ) := [(0, 0), (2, 0), (1, 0), (3, 0)]

set_option maxRecDepth 200000 in
private def checks : CheckTree :=
  CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (SymTerm.var (Var.tid)) == some 0))) (CheckTree.leaf ((checkWarpPerm (t_36) == some 2)))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_38) == some 1))) (CheckTree.leaf ((checkWarpPerm (t_40) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((bm_1.find (Var.tid) == some (0, 127)))) (CheckTree.leaf ((bm_3.find (Var.tid) == some (0, 15))))) (CheckTree.node (CheckTree.leaf ((fs_0.all AffForm.noLocal))) (CheckTree.leaf ((bm_0.find (Var.iter 0) == none)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkInfLeafRange ({ lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) i_1)) (CheckTree.leaf (checkInfSelpHull i_0 i_1 i_1))) (CheckTree.node (CheckTree.leaf (i_0.nonnegB)) (CheckTree.leaf (checkInfSelpHull i_1 i_0 i_1)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.tid)))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0))))) (CheckTree.node (CheckTree.leaf (i_1.nonnegB)) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_33))) (CheckTree.leaf (InfDyEst.leWeaken i_0 i_1))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (InfDyEst.leWeaken i_1 i_1)) (CheckTree.leaf (noMathOps (t_34)))) (CheckTree.node (CheckTree.leaf (substTidSafe (t_34))) (CheckTree.leaf (checkKeysFullMask 2 1 lse_0_mKeys)))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_36) == some 2))) (CheckTree.leaf ((checkWarpPerm (t_38) == some 1)))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_40) == some 3))) (CheckTree.node (CheckTree.leaf ((((⟨(-6671616655019213), (-37)⟩ : Dy)).abs.max ((⟨2307, 2⟩ : Dy)).abs).le (Dy.ofInt (2 ^ 17)))) (CheckTree.leaf (((⟨(-6671616655019213), (-37)⟩ : Dy)).le ((⟨2307, 2⟩ : Dy)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((((Dy.nearestUnit .fp32).mul (((⟨(-6671616655019213), (-37)⟩ : Dy)).abs.max ((⟨2307, 2⟩ : Dy)).abs)).add ⟨1, -124⟩).le ⟨1, -6⟩)) (CheckTree.leaf (checkKeysFullMask 2 1 lse_0_sKeys))) (CheckTree.node (CheckTree.leaf (checkLseTotal (⟨(-6671616655019213), (-37)⟩ : Dy) (⟨2307, 2⟩ : Dy) 4 2 2 d_1)) (CheckTree.leaf (WriteDyEst.Fits (WriteDyEst.inf .fp32 i_2) (some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkConst .fp32 0 d_2)) (CheckTree.leaf (checkMagOfDyEst d_2 m_0))) (CheckTree.node (CheckTree.leaf ((bm_7.find (Var.tid) == some (0, 127)))) (CheckTree.node (CheckTree.leaf (noLocalVars (t_70))) (CheckTree.leaf (((evalAffGo bm_7 fs_1 36 (t_12)).1 == some (0, 15)))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkLseScale (⟨(-6671616655019213), (-37)⟩ : Dy) (⟨2307, 2⟩ : Dy) d_1 d_3)) (CheckTree.leaf (SymTerm.noRounding (t_12)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))) (CheckTree.leaf ((d_3.rel.nonneg && d_3.abs.nonneg))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_20))) (CheckTree.leaf (checkCondSplit bm_7 fs_1 (t_20) true (CondSplit.leaf 36)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_18))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_7 fs_1 (t_18) false (CondSplit.leaf 36))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_3 m_1)) (CheckTree.leaf (checkLeafRange (-6 : ℚ) 6 d_4))) (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_4 m_2)) (CheckTree.leaf (checkMagSelpHull m_0 m_2 m_2)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_70))) (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_70)).1 == some (2, 4))))) (CheckTree.node (CheckTree.leaf (checkFmaFoldFp32 true 1 4 m_0 m_1 m_2 d_5 m_3)) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.tid)))) (CheckTree.leaf (SymTerm.noRounding (t_82)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_1 fs_0 (t_82) false (CondSplit.leaf 36))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0))))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_70))) (CheckTree.leaf (noLocalVars (t_70))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_70)).1 == some (2, 4)))) (CheckTree.leaf (checkFit .bf16 false d_5.rel d_5.abs d_5.lo d_5.hi d_6))) (CheckTree.node (CheckTree.leaf (checkMagCvt .bf16 m_3 m_4)) (CheckTree.node (CheckTree.leaf (WriteDyEst.Fits (WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4))) (some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ))))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_70))) (CheckTree.leaf (noLocalVars (t_70)))) (CheckTree.node (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_70)).1 == some (2, 4)))) (CheckTree.leaf (SymTerm.noRounding (t_82))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_1 fs_0 (t_82) false (CondSplit.leaf 36))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0))))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_70))) (CheckTree.node (CheckTree.leaf (noLocalVars (t_70))) (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_70)).1 == some (2, 4))))))))))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem checks_ok : checks.allTrue = true := by decide

private theorem rdef_inf_0_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (15 : ℤ)) :
    i_1.Holds unspecified (envAt env0 rd_4.depth tv kv) M0 .fp32 rd_4.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_4.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_4.reads (envAt env0 rd_4.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) tv kv
  have hbm : IntBndsHold bm_4 (envAt env0 rd_4.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_4.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_4.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have hi_0 : i_0.Holds unspecified (envAt env0 rd_4.depth tv kv) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_1 : i_1.Holds unspecified (envAt env0 rd_4.depth tv kv) M0 .fp32 (t_57) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hi_2 : i_1.Holds unspecified (envAt env0 rd_4.depth tv kv) M0 .fp32 (t_58) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hi_0 hi_1
  have hi_3 : i_1.Holds unspecified (envAt env0 rd_4.depth tv kv) M0 .fp32 (t_59) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hi_0 hi_2
  have hi_4 : i_0.Holds unspecified (envAt env0 rd_4.depth tv kv) M0 .fp32 (t_60) := rule_infOpaque rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hi_5 : i_1.Holds unspecified (envAt env0 rd_4.depth tv kv) M0 .fp32 (t_61) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hi_3 hi_4
  exact hi_5

private theorem lse_0_msafe_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {t : ℤ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env) (ht0 : 0 ≤ t) (ht1 : t < (summary.ntid : ℤ)) :
    BasesHold lse_0_bases (⟨(-6671616655019213), (-37)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t ∧
    MSafeHolds true lse_0_bases (⟨(-6671616655019213), (-37)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t lse_0_mKeys (t_42) (t_43) := by
  have ht31 : t < 2 ^ 31 := by have : (summary.ntid : ℤ) ≤ 2 ^ 31 := (by decide); omega
  have hbm0_env0 : IntBndsHold bm_0 env0 := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)
  have hfs0_env0 : AffFactsHold fs_0 env0 M0 := AffFactsHold_nil env0 M0
  have _ := hbm0_env0; have _ := hfs0_env0
  have hBases : BasesHold lse_0_bases (⟨(-6671616655019213), (-37)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t := by
    refine ⟨(CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun b hb => ?_⟩
    simp only [lse_0_bases, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl
    · refine ⟨(CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))), (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))), fun g hg => ?_⟩
      have hwx := warpXor_lt_ntid (ntid := summary.ntid) (by decide) ht0 ht1 hg
      have hagreeW : EnvGlobalAgree env0 (envSetTid env (warpXor t g)) := hagree.envSetTid (warpXor t g)
      have hbmEnv : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil _)
      have hbmWt : IntBndsHold bm_1 (envSetTid env (warpXor t g)) := IntBndsHold_envSetTid hbmEnv hwx.1 (by omega)
      have hfsW : AffFactsHold fs_0 (envSetTid env (warpXor t g)) M0 := AffFactsHold_nil _ M0
      have _ := hbmWt; have _ := hfsW
      have hi_0 : i_1.Holds unspecified (envSetTid env (warpXor t g)) M0 .fp32 (t_34) := by
        refine rule_selpBranch_inf (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (fun hc1 => ?_) (fun hc0 => ?_)
        · have _ := hc1
          have hbm_2 : IntBndsHold bm_2 (envSetTid env (warpXor t g)) := intBndsHold_of_setp_gt_const_true (ty := { basic := Basic.s, width := Width.w32 }) (c := 15) hbmWt (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (by decide) (by decide) (by decide) (by decide) hc1
          have hi_0 : i_0.Holds unspecified (envSetTid env (warpXor t g)) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
          exact hi_0
        · have _ := hc0
          have hbm_3 : IntBndsHold bm_3 (envSetTid env (warpXor t g)) := intBndsHold_of_setp_gt_const_false (ty := { basic := Basic.s, width := Width.w32 }) (c := 15) hbmWt (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (by decide) (by decide) (by decide) (by decide) hc0
          have hi_0 : i_1.Holds unspecified (envSetTid env (warpXor t g)) M0 .fp32 (SymTerm.app2 (Fn2.readOf 0 158 0) (SymTerm.var (Var.tid)) (SymTerm.var (Var.iter 0))) := rule_inf_readOf_bounded hruns hagreeW (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (15 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_3 .tid 0 15 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => rdef_inf_0_holds hisa hparams hruns hdreads hbm0_env0 hfs0_env0 tv kv ht.1 ht.2)
          exact hi_0
      exact rule_infWeaken (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hi_0
  have hp_0 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hp_1 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hp_2 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hp_3 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hmx_0 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_0
  have hmx_1 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_1
  have hmx_2 := rule_maxNode_max hmx_0 hmx_1
  have hmx_3 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_2
  have hmx_4 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_3
  have hmx_5 := rule_maxNode_max hmx_3 hmx_4
  have hmx_6 := rule_maxNode_max hmx_2 hmx_5
  exact ⟨hBases, rule_mSafe_of_max (mKeys := lse_0_mKeys) (by decide) hmx_6⟩

private theorem lse_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {t : ℤ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env) (ht0 : 0 ≤ t) (ht1 : t < (summary.ntid : ℤ))
    (htid : env .tid = some (.int t)) :
    BasesHold lse_0_bases (⟨(-6671616655019213), (-37)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t ∧
    LseBoundRel lse_0_bases (⟨(-6671616655019213), (-37)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t lse_0_mKeys d_1 (t_48) := by
  have ht31 : t < 2 ^ 31 := by have : (summary.ntid : ℤ) ≤ 2 ^ 31 := (by decide); omega
  obtain ⟨hBases, hMSafe⟩ := lse_0_msafe_holds hisa hparams hruns hdreads hagree ht0 ht1
  have hDeltaSmall := (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hSz17 := (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hMMask := (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hp_21 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hp_22 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hp_23 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
  have hp_0 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))
  have hms_0 := rule_mSafe_self ht0 htid hMSafe
  have hms_1 := rule_mSafe_perm ht0 ht31 htid hp_21 (keys_xor_closed_of_fullMask hMMask (g := 2) (nat_lt_of_blt rfl)) hMSafe
  have hms_2 := rule_mSafe_perm ht0 ht31 htid hp_22 (keys_xor_closed_of_fullMask hMMask (g := 1) (nat_lt_of_blt rfl)) hMSafe
  have hms_3 := rule_mSafe_perm ht0 ht31 htid hp_23 (keys_xor_closed_of_fullMask hMMask (g := 3) (nat_lt_of_blt rfl)) hMSafe
  have hsm_0 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_0 (keys_contains_of_fullMask hMMask (m := 0) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_0 (constRight := true)
  have hsm_1 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_21 (keys_contains_of_fullMask hMMask (m := 2) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_1 (constRight := true)
  have hsm_2 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_0 hsm_1
  have hsm_3 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_22 (keys_contains_of_fullMask hMMask (m := 1) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_2 (constRight := true)
  have hsm_4 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_23 (keys_contains_of_fullMask hMMask (m := 3) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_3 (constRight := true)
  have hsm_5 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_3 hsm_4
  have hsm_6 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_2 hsm_5
  exact ⟨hBases, rule_lseTotal (sKeys := lse_0_sKeys) (log2Ceil := 2) (depth := 2) hisa (keys_cover_of_fullMask hMMask (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) hSz17 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) hms_0 hsm_6⟩

private theorem rdef_dy_1_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    d_3.Holds unspecified (envAt env0 rd_3.depth tv kv) M0 .fp32 rd_3.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_3.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_3.reads (envAt env0 rd_3.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv
  have hbm : IntBndsHold bm_5 (envAt env0 rd_3.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_3.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_3.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have h_0 : d_3.Holds unspecified (envAt env0 rd_3.depth tv kv) M0 .fp32 (t_49) := by
    have hlse := lse_0_holds hisa hparams hruns hdreads hagree ht1 (by have : (summary.ntid : ℤ) = 128 := rfl; omega) rfl
    exact rule_lseScale hisa ht1 (by omega) rfl hlse.1 (r := 0) (nat_lt_of_blt rfl) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (keys_contains_of_fullMask (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) (m := 0) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) hlse.2 (constRight := true)
  exact h_0

private theorem rdef_dy_2_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv nTrips : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ))
    (hk1 : (0 : ℤ) ≤ kv) (hk2 : kv < nTrips) (hkLe : kv ≤ (3 : ℤ))
    (hkEq : (t_70).evalVal env0 M0 = some (.int nTrips)) :
    d_3.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 rd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_0.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_0.reads (envAt env0 rd_0.depth tv kv) M0 := hdreads.1 _ (List.Mem.head _) tv kv
  have hbm : IntBndsHold bm_7 (envAt env0 rd_0.depth tv kv) := IntBndsHold_envAt hbm0 rd_0.depth tv kv ht1 ht2 hk1 hkLe
  have hfsBase : AffFactsHold fs_0 (envAt env0 rd_0.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hfs0
  have hkEq' : (t_70).evalVal (envAt env0 rd_0.depth tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))]
  have hfs : AffFactsHold fs_1 (envAt env0 rd_0.depth tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm hfsBase 36 rd_0.depth (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq' hk2) hfsBase
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have h_0 : d_3.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_21) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := (evalAffGo_sound hbm hfs 36 (t_12) _ htv).1 0 15 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))); injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => rdef_dy_1_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
  have h_1 : d_3.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_22) := rule_selp_deadElse_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) hbm hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_0
  have h_2 : d_3.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_23) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) hbm hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) h_1
  exact h_2

private theorem fmafold_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_5.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 86) tArg (t_70)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 86) tArg (t_70)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_62, t_69)]) (fuel := 36) (tripsMax := 4) hruns hagree hbm0 hfs0 (List.Mem.head _) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_0.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.head _) tv 0
    have hbm_init : IntBndsHold bm_6 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_2.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (3 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_70) _ hkEq).1 (2) (4) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_0.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.head _) tv kv
    have hbm_p : IntBndsHold bm_7 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hgfs_e
    have hkEq_p : (t_70).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_2_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
      have h_2 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_68) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_68) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_69) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem fmafold_1_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_5.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 87) tArg (t_70)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 87) tArg (t_70)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_62, t_72)]) (fuel := 36) (tripsMax := 4) hruns hagree hbm0 hfs0 (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_1.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.head _)) tv 0
    have hbm_init : IntBndsHold bm_6 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_2.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (3 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_70) _ hkEq).1 (2) (4) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_1.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.head _)) tv kv
    have hbm_p : IntBndsHold bm_7 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hgfs_e
    have hkEq_p : (t_70).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_2_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
      have h_2 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_71) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_71) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_72) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem fmafold_2_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_5.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 84) tArg (t_70)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 84) tArg (t_70)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_62, t_76)]) (fuel := 36) (tripsMax := 4) hruns hagree hbm0 hfs0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_2.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv 0
    have hbm_init : IntBndsHold bm_6 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_2.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (3 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_70) _ hkEq).1 (2) (4) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_2.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv
    have hbm_p : IntBndsHold bm_7 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hgfs_e
    have hkEq_p : (t_70).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_2_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
      have h_2 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_75) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_75) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_76) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem fmafold_3_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_5.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 85) tArg (t_70)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 424 3 85) tArg (t_70)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_62, t_78)]) (fuel := 36) (tripsMax := 4) hruns hagree hbm0 hfs0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_3.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv 0
    have hbm_init : IntBndsHold bm_6 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_2.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (3 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_70) _ hkEq).1 (2) (4) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_3.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv
    have hbm_p : IntBndsHold bm_7 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) hgfs_e
    have hkEq_p : (t_70).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_2_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))
      have h_2 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_77) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_62) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_77) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_78) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem write_0_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_0 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.inf .fp32 i_2).Holds unspecified env M0 w_0.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.inf .fp32 i_2).Holds unspecified env M0 (t_48) := by
    obtain ⟨t, htEq, ht0, ht1⟩ := htid
    exact (lse_0_holds hisa hparams hruns hdreads hagree ht0 ht1 htEq).2.to_infDyEst
  exact hw_0

private theorem write_1_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_1 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.inf .fp32 i_2).Holds unspecified env M0 w_1.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.inf .fp32 i_2).Holds unspecified env M0 (t_48) := by
    obtain ⟨t, htEq, ht0, ht1⟩ := htid
    exact (lse_0_holds hisa hparams hruns hdreads hagree ht0 ht1 htEq).2.to_infDyEst
  exact hw_0

private theorem write_2_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_2 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4))).Holds unspecified env M0 w_2.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_5.Holds unspecified env M0 .fp32 (t_83) := (fmafold_0_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_1 : d_5.Holds unspecified env M0 .fp32 (t_84) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) h_0
  have h_2 : d_5.Holds unspecified env M0 .fp32 (t_85) := (fmafold_1_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_3 : d_5.Holds unspecified env M0 .fp32 (t_86) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) h_2
  have hm_0 : m_3.Holds unspecified env M0 .fp32 (t_83) := (fmafold_0_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (t_84) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hm_0
  have hm_2 : m_3.Holds unspecified env M0 .fp32 (t_85) := (fmafold_1_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_3 : m_3.Holds unspecified env M0 .fp32 (t_86) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hm_2
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4))).Holds unspecified env M0 (t_87) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) h_1 h_3 hm_1 hm_3
  exact hw_0

private theorem write_3_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_3 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4))).Holds unspecified env M0 w_3.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_5.Holds unspecified env M0 .fp32 (t_88) := (fmafold_2_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_1 : d_5.Holds unspecified env M0 .fp32 (t_89) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) h_0
  have h_2 : d_5.Holds unspecified env M0 .fp32 (t_90) := (fmafold_3_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_3 : d_5.Holds unspecified env M0 .fp32 (t_91) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) h_2
  have hm_0 : m_3.Holds unspecified env M0 .fp32 (t_88) := (fmafold_2_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (t_89) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hm_0
  have hm_2 : m_3.Holds unspecified env M0 .fp32 (t_90) := (fmafold_3_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_3 : m_3.Holds unspecified env M0 .fp32 (t_91) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) hm_2
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4))).Holds unspecified env M0 (t_92) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))) h_1 h_3 hm_1 hm_3
  exact hw_0

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨[(WriteDyEst.inf .fp32 i_2)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.inf .fp32 i_2), List.Mem.head _, write_0_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.inf .fp32 i_2)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.inf .fp32 i_2), List.Mem.head _, write_1_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4))), List.Mem.head _, write_2_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_6, d_6) (some (m_4, m_4))), List.Mem.head _, write_3_holds hisa hreads hparams htid hruns hdreads⟩⟩

#print axioms write_fits

end FA_2.flash_fwd_splitkv_combine_kernel.«318582dc9f».Numerics
