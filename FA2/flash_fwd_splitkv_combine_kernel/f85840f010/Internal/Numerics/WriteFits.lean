import Reconstruct.Numerics.InfReplay
import FA2.flash_fwd_splitkv_combine_kernel.f85840f010.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `flash_fwd_splitkv_combine_kernel` (sm90, `f85840f010`).

All floating-point error propagation & tolerance inequalities are verified strictly inside
Lean's kernel via ONE balanced `CheckTree` (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open FA_2.flash_fwd_splitkv_combine_kernel.f85840f010.Numerics

namespace FA_2.flash_fwd_splitkv_combine_kernel.f85840f010.Numerics

private def d_0 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨(-6671616655019213), (-37)⟩ : Dy), (⟨2307, 2⟩ : Dy)⟩
private def d_1 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨(-3335808327509607), (-36)⟩ : Dy), (⟨2307, 2⟩ : Dy)⟩
private def d_2 : DyEst := ⟨(⟨1, (-24)⟩ : Dy), (⟨1040524216688709, (-68)⟩ : Dy), (⟨(-3335808327509607), (-36)⟩ : Dy), (⟨154901552815, (-24)⟩ : Dy)⟩
private def d_3 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy)⟩
private def d_4 : DyEst := ⟨(⟨3645076430948395, (-60)⟩ : Dy), (⟨1, (-124)⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨1, 0⟩ : Dy)⟩
private def d_5 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨(-3), 1⟩ : Dy), (⟨3, 1⟩ : Dy)⟩
private def d_6 : DyEst := ⟨(⟨0, 0⟩ : Dy), (⟨342553159416611, (-47)⟩ : Dy), (⟨(-3), 8⟩ : Dy), (⟨3, 8⟩ : Dy)⟩
private def d_7 : DyEst := ⟨(⟨1, (-8)⟩ : Dy), (⟨1375565030782329, (-49)⟩ : Dy), (⟨(-3), 8⟩ : Dy), (⟨3, 8⟩ : Dy)⟩
private def m_0 : MagDyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy)⟩
private def m_1 : MagDyEst := ⟨(⟨3645076430948395, (-60)⟩ : Dy), (⟨1, (-124)⟩ : Dy), (⟨1, 0⟩ : Dy)⟩
private def m_2 : MagDyEst := ⟨(⟨0, 0⟩ : Dy), (⟨0, 0⟩ : Dy), (⟨3, 1⟩ : Dy)⟩
private def m_3 : MagDyEst := ⟨(⟨913475091777629, (-58)⟩ : Dy), (⟨2322408896797665, (-165)⟩ : Dy), (⟨3, 8⟩ : Dy)⟩
private def m_4 : MagDyEst := ⟨(⟨4085886521395019, (-59)⟩ : Dy), (⟨145718089182975, (-161)⟩ : Dy), (⟨3, 8⟩ : Dy)⟩
private def i_0 : InfDyEst := ⟨none, true, false⟩
private def i_1 : InfDyEst := ⟨some d_0, true, false⟩
private def i_2 : InfDyEst := ⟨some d_1, true, false⟩
private def i_3 : InfDyEst := ⟨some d_2, false, true⟩
private def bm_0 : IntBndMap := summaryBnds summary []
private def bm_1 : IntBndMap := bm_0.set Var.tid 0 ((summary.ntid : ℤ) - 1)
private def bm_2 : IntBndMap := bm_0.set (Var.tid) 0 127
private def bm_3 : IntBndMap := bm_2.set (Var.partIndex 192 0) 0 0
private def bm_4 : IntBndMap := bm_2.set (Var.partIndex 192 0) 1 1
private def bm_5 : IntBndMap := bm_2.set (Var.partIndex 192 0) 2 2
private def bm_6 : IntBndMap := bm_2.set (Var.partIndex 192 0) 3 3
private def bm_7 : IntBndMap := bm_2.set (Var.iter 0) 0 0
private def bm_8 : IntBndMap := bm_2.set (Var.iter 0) 0 127
private def bm_9 : IntBndMap := bm_8.set (Var.iter 0) 0 63
private def bm_10 : IntBndMap := bm_8.set (Var.iter 0) 64 127
private def bm_11 : IntBndMap := bm_9.set (Var.iter 0) 0 31
private def bm_12 : IntBndMap := bm_9.set (Var.iter 0) 32 63
private def bm_13 : IntBndMap := bm_10.set (Var.iter 0) 64 95
private def bm_14 : IntBndMap := bm_10.set (Var.iter 0) 96 127
private def fs_0 : List AffForm := []
private def fs_1 : List AffForm := tripLtFact bm_8 fs_0 36 0 (t_373) :: fs_0
private def lse_0_bases : List SymTerm := [t_112, t_113, t_114, t_115]
private def lse_0_mKeys : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (16, 0), (16, 1), (16, 2), (16, 3), (8, 0), (8, 1), (8, 2), (8, 3), (24, 0), (24, 1), (24, 2), (24, 3), (4, 0), (4, 1), (4, 2), (4, 3), (20, 0), (20, 1), (20, 2), (20, 3), (12, 0), (12, 1), (12, 2), (12, 3), (28, 0), (28, 1), (28, 2), (28, 3), (2, 0), (2, 1), (2, 2), (2, 3), (18, 0), (18, 1), (18, 2), (18, 3), (10, 0), (10, 1), (10, 2), (10, 3), (26, 0), (26, 1), (26, 2), (26, 3), (6, 0), (6, 1), (6, 2), (6, 3), (22, 0), (22, 1), (22, 2), (22, 3), (14, 0), (14, 1), (14, 2), (14, 3), (30, 0), (30, 1), (30, 2), (30, 3), (1, 0), (1, 1), (1, 2), (1, 3), (17, 0), (17, 1), (17, 2), (17, 3), (9, 0), (9, 1), (9, 2), (9, 3), (25, 0), (25, 1), (25, 2), (25, 3), (5, 0), (5, 1), (5, 2), (5, 3), (21, 0), (21, 1), (21, 2), (21, 3), (13, 0), (13, 1), (13, 2), (13, 3), (29, 0), (29, 1), (29, 2), (29, 3), (3, 0), (3, 1), (3, 2), (3, 3), (19, 0), (19, 1), (19, 2), (19, 3), (11, 0), (11, 1), (11, 2), (11, 3), (27, 0), (27, 1), (27, 2), (27, 3), (7, 0), (7, 1), (7, 2), (7, 3), (23, 0), (23, 1), (23, 2), (23, 3), (15, 0), (15, 1), (15, 2), (15, 3), (31, 0), (31, 1), (31, 2), (31, 3)]
private def lse_0_sKeys : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (16, 0), (16, 1), (16, 2), (16, 3), (8, 0), (8, 1), (8, 2), (8, 3), (24, 0), (24, 1), (24, 2), (24, 3), (4, 0), (4, 1), (4, 2), (4, 3), (20, 0), (20, 1), (20, 2), (20, 3), (12, 0), (12, 1), (12, 2), (12, 3), (28, 0), (28, 1), (28, 2), (28, 3), (2, 0), (2, 1), (2, 2), (2, 3), (18, 0), (18, 1), (18, 2), (18, 3), (10, 0), (10, 1), (10, 2), (10, 3), (26, 0), (26, 1), (26, 2), (26, 3), (6, 0), (6, 1), (6, 2), (6, 3), (22, 0), (22, 1), (22, 2), (22, 3), (14, 0), (14, 1), (14, 2), (14, 3), (30, 0), (30, 1), (30, 2), (30, 3), (1, 0), (1, 1), (1, 2), (1, 3), (17, 0), (17, 1), (17, 2), (17, 3), (9, 0), (9, 1), (9, 2), (9, 3), (25, 0), (25, 1), (25, 2), (25, 3), (5, 0), (5, 1), (5, 2), (5, 3), (21, 0), (21, 1), (21, 2), (21, 3), (13, 0), (13, 1), (13, 2), (13, 3), (29, 0), (29, 1), (29, 2), (29, 3), (3, 0), (3, 1), (3, 2), (3, 3), (19, 0), (19, 1), (19, 2), (19, 3), (11, 0), (11, 1), (11, 2), (11, 3), (27, 0), (27, 1), (27, 2), (27, 3), (7, 0), (7, 1), (7, 2), (7, 3), (23, 0), (23, 1), (23, 2), (23, 3), (15, 0), (15, 1), (15, 2), (15, 3), (31, 0), (31, 1), (31, 2), (31, 3)]

set_option maxRecDepth 200000 in
private def checks : CheckTree :=
  CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (SymTerm.var (Var.tid)) == some 0))) (CheckTree.leaf ((checkWarpPerm (t_117) == some 16)))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_122) == some 8))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_127) == some 24))) (CheckTree.leaf ((checkWarpPerm (t_132) == some 4)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_138) == some 20))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_143) == some 12))) (CheckTree.leaf ((checkWarpPerm (t_148) == some 28))))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_153) == some 2))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_159) == some 18))) (CheckTree.leaf ((checkWarpPerm (t_164) == some 10))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_169) == some 26))) (CheckTree.leaf ((checkWarpPerm (t_174) == some 6)))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_180) == some 22))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_185) == some 14))) (CheckTree.leaf ((checkWarpPerm (t_190) == some 30)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_195) == some 1))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_201) == some 17))) (CheckTree.leaf ((checkWarpPerm (t_206) == some 9))))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_211) == some 25))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_216) == some 5))) (CheckTree.leaf ((checkWarpPerm (t_222) == some 21)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_227) == some 13))) (CheckTree.leaf ((checkWarpPerm (t_232) == some 29)))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_237) == some 3))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_243) == some 19))) (CheckTree.leaf ((checkWarpPerm (t_248) == some 11)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_253) == some 27))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_258) == some 7))) (CheckTree.leaf ((checkWarpPerm (t_264) == some 23))))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_269) == some 15))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_274) == some 31))) (CheckTree.leaf ((bm_1.find (Var.tid) == some (0, 127)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((fs_0.all AffForm.noLocal))) (CheckTree.leaf ((bm_0.find (Var.iter 0) == none)))) (CheckTree.node (CheckTree.leaf (checkInfLeafRange ({ lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) i_1)) (CheckTree.node (CheckTree.leaf (checkInfSelpHull i_0 i_1 i_1)) (CheckTree.leaf (i_0.nonnegB))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkInfSelpHull i_1 i_0 i_1)) (CheckTree.node (CheckTree.leaf (checkInfSelpHull i_1 i_1 i_2)) (CheckTree.leaf (checkInfSelpHull i_1 i_2 i_2)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.tid)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 0) (SymTerm.const 0)))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (i_2.nonnegB)) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0))))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 1) (SymTerm.const 0)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 2) (SymTerm.const 0))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.app2 (Fn2.idxCons) (SymTerm.const 3) (SymTerm.const 0)))) (CheckTree.leaf (noMathOps (t_112))))) (CheckTree.node (CheckTree.leaf (substTidSafe (t_112))) (CheckTree.node (CheckTree.leaf (InfDyEst.leWeaken i_2 i_2)) (CheckTree.leaf (noMathOps (t_113))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (substTidSafe (t_113))) (CheckTree.leaf (noMathOps (t_114)))) (CheckTree.node (CheckTree.leaf (substTidSafe (t_114))) (CheckTree.node (CheckTree.leaf (noMathOps (t_115))) (CheckTree.leaf (substTidSafe (t_115)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkKeysFullMask 5 4 lse_0_mKeys)) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_117) == some 16))) (CheckTree.leaf ((checkWarpPerm (t_122) == some 8))))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_127) == some 24))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_132) == some 4))) (CheckTree.leaf ((checkWarpPerm (t_138) == some 20)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_143) == some 12))) (CheckTree.leaf ((checkWarpPerm (t_148) == some 28)))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_153) == some 2))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_159) == some 18))) (CheckTree.leaf ((checkWarpPerm (t_164) == some 10)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_169) == some 26))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_174) == some 6))) (CheckTree.leaf ((checkWarpPerm (t_180) == some 22))))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_185) == some 14))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_190) == some 30))) (CheckTree.leaf ((checkWarpPerm (t_195) == some 1))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_201) == some 17))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_206) == some 9))) (CheckTree.leaf ((checkWarpPerm (t_211) == some 25))))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_216) == some 5))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_222) == some 21))) (CheckTree.leaf ((checkWarpPerm (t_227) == some 13)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_232) == some 29))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_237) == some 3))) (CheckTree.leaf ((checkWarpPerm (t_243) == some 19))))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_248) == some 11))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_253) == some 27))) (CheckTree.leaf ((checkWarpPerm (t_258) == some 7)))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_264) == some 23))) (CheckTree.leaf ((checkWarpPerm (t_269) == some 15)))) (CheckTree.node (CheckTree.leaf ((checkWarpPerm (t_274) == some 31))) (CheckTree.node (CheckTree.leaf ((((⟨(-3335808327509607), (-36)⟩ : Dy)).abs.max ((⟨2307, 2⟩ : Dy)).abs).le (Dy.ofInt (2 ^ 17)))) (CheckTree.leaf (((⟨(-3335808327509607), (-36)⟩ : Dy)).le ((⟨2307, 2⟩ : Dy))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((((Dy.nearestUnit .fp32).mul (((⟨(-3335808327509607), (-36)⟩ : Dy)).abs.max ((⟨2307, 2⟩ : Dy)).abs)).add ⟨1, -124⟩).le ⟨1, -6⟩)) (CheckTree.node (CheckTree.leaf (checkKeysFullMask 5 4 lse_0_sKeys)) (CheckTree.leaf (checkLseTotal (⟨(-3335808327509607), (-36)⟩ : Dy) (⟨2307, 2⟩ : Dy) 128 7 8 d_2)))) (CheckTree.node (CheckTree.leaf (WriteDyEst.Fits (WriteDyEst.inf .fp32 i_3) (some (.allclose ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 13, den := 10000000, den_nz := by decide, reduced := by decide } : ℚ))))) (CheckTree.node (CheckTree.leaf (checkConst .fp32 0 d_3)) (CheckTree.leaf (checkMagOfDyEst d_3 m_0)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((bm_8.find (Var.tid) == some (0, 127)))) (CheckTree.leaf (noLocalVars (t_373)))) (CheckTree.node (CheckTree.leaf ((bm_8.find (Var.iter 0) == some (0, 127)))) (CheckTree.node (CheckTree.leaf ((bm_9.find (Var.iter 0) == some (0, 63)))) (CheckTree.leaf (((evalAffGo bm_11 fs_1 36 (t_40)).1 == some (0, 127))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkLseScale (⟨(-3335808327509607), (-36)⟩ : Dy) (⟨2307, 2⟩ : Dy) d_2 d_4)) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_40))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))))) (CheckTree.node (CheckTree.leaf ((d_4.rel.nonneg && d_4.abs.nonneg))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_78))) (CheckTree.leaf (checkCondSplit bm_11 fs_1 (t_78) true (CondSplit.leaf 36)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_72))) (CheckTree.leaf (checkCondSplit bm_11 fs_1 (t_72) false (CondSplit.leaf 36)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_71))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_11 fs_1 (t_71) false (CondSplit.leaf 36))) (CheckTree.leaf (SymTerm.noRounding (t_70)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_11 fs_1 (t_70) false (CondSplit.leaf 36))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_68))) (CheckTree.leaf (checkCondSplit bm_11 fs_1 (t_68) false (CondSplit.leaf 36))))) (CheckTree.node (CheckTree.leaf (((evalAffGo bm_12 fs_1 36 (t_47)).1 == some (0, 127)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_47))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_81))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_12 fs_1 (t_81) true (CondSplit.leaf 36))) (CheckTree.leaf (checkCondSplit bm_12 fs_1 (t_78) false (CondSplit.leaf 36))))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_12 fs_1 (t_72) false (CondSplit.leaf 36))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_12 fs_1 (t_71) false (CondSplit.leaf 36))) (CheckTree.leaf (checkCondSplit bm_12 fs_1 (t_70) false (CondSplit.leaf 36)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_12 fs_1 (t_68) false (CondSplit.leaf 36))) (CheckTree.node (CheckTree.leaf ((bm_10.find (Var.iter 0) == some (64, 127)))) (CheckTree.leaf (((evalAffGo bm_13 fs_1 36 (t_54)).1 == some (0, 127)))))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_54))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))) (CheckTree.leaf (SymTerm.noRounding (t_84))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_13 fs_1 (t_84) true (CondSplit.leaf 36))) (CheckTree.leaf (checkCondSplit bm_13 fs_1 (t_81) false (CondSplit.leaf 36)))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_13 fs_1 (t_78) false (CondSplit.leaf 36))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_13 fs_1 (t_72) false (CondSplit.leaf 36))) (CheckTree.leaf (checkCondSplit bm_13 fs_1 (t_71) false (CondSplit.leaf 36)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (((evalAffGo bm_14 fs_1 36 (t_61)).1 == some (0, 127)))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_61))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_87))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_14 fs_1 (t_87) true (CondSplit.leaf 36))) (CheckTree.leaf (checkCondSplit bm_14 fs_1 (t_84) false (CondSplit.leaf 36))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_14 fs_1 (t_81) false (CondSplit.leaf 36))) (CheckTree.leaf (checkCondSplit bm_14 fs_1 (t_78) false (CondSplit.leaf 36)))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_14 fs_1 (t_72) false (CondSplit.leaf 36))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_14 fs_1 (t_71) false (CondSplit.leaf 36))) (CheckTree.leaf (checkCondSplit bm_10 fs_1 (t_70) false (CondSplit.leaf 36)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_10 fs_1 (t_68) false (CondSplit.leaf 36))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))) (CheckTree.leaf (checkMagOfDyEst d_4 m_1)))) (CheckTree.node (CheckTree.leaf (checkLeafRange (-6 : ℚ) 6 d_5)) (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_5 m_2)) (CheckTree.leaf (checkMagSelpHull m_0 m_2 m_2))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_373))) (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_373)).1 == some (2, 128))))) (CheckTree.node (CheckTree.leaf (checkFmaFoldFp32 true 1 128 m_0 m_1 m_2 d_6 m_3)) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.tid)))) (CheckTree.leaf (SymTerm.noRounding (t_385)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkCondSplit bm_1 fs_0 (t_385) false (CondSplit.leaf 36))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))) (CheckTree.leaf (SymTerm.noRounding (t_373))))) (CheckTree.node (CheckTree.leaf (noLocalVars (t_373))) (CheckTree.node (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_373)).1 == some (2, 128)))) (CheckTree.leaf (checkFit .bf16 false d_6.rel d_6.abs d_6.lo d_6.hi d_7)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagCvt .bf16 m_3 m_4)) (CheckTree.node (CheckTree.leaf (WriteDyEst.Fits (WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4))) (some (.scaled ({ num := 2, den := 125, den_nz := by decide, reduced := by decide } : ℚ) ({ num := 1, den := 100000, den_nz := by decide, reduced := by decide } : ℚ))))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_373))) (CheckTree.node (CheckTree.leaf (noLocalVars (t_373))) (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_373)).1 == some (2, 128))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_385))) (CheckTree.node (CheckTree.leaf (checkCondSplit bm_1 fs_0 (t_385) false (CondSplit.leaf 36))) (CheckTree.leaf (SymTerm.noRounding (SymTerm.var (Var.iter 0)))))) (CheckTree.node (CheckTree.leaf (SymTerm.noRounding (t_373))) (CheckTree.node (CheckTree.leaf (noLocalVars (t_373))) (CheckTree.leaf (((evalAffGo bm_0 fs_0 36 (t_373)).1 == some (2, 128)))))))))))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem checks_ok : checks.allTrue = true := by decide

private theorem fdef_inf_0_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [0]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [0] rfl
  have hbm : IntBndsHold bm_3 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 0 (Var.partIndex 192 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have hi_0 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_1 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_351) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_2 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_352) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_0 hi_1
  have hi_3 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_4 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_354) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_5 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_355) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_3 hi_4
  have hi_6 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_7 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_356) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_8 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_357) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_6 hi_7
  have hi_9 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_10 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_358) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_11 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_359) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_9 hi_10
  have hi_12 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_360) := rule_infOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hi_13 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_361) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hi_11 hi_12
  have hi_14 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_362) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_8 hi_13
  have hi_15 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_363) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_5 hi_14
  have hi_16 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [0]) M0 .fp32 (t_364) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_2 hi_15
  exact hi_16

private theorem fdef_inf_1_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [1]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [1] rfl
  have hbm : IntBndsHold bm_4 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 1 (Var.partIndex 192 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have hi_0 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_1 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_351) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_2 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_352) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_0 hi_1
  have hi_3 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_4 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_354) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_5 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_355) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_3 hi_4
  have hi_6 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_7 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_356) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_8 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_357) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_6 hi_7
  have hi_9 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_10 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_358) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_11 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_359) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_9 hi_10
  have hi_12 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_360) := rule_infOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hi_13 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_361) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hi_11 hi_12
  have hi_14 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_362) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_8 hi_13
  have hi_15 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_363) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_5 hi_14
  have hi_16 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [1]) M0 .fp32 (t_364) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_2 hi_15
  exact hi_16

private theorem fdef_inf_2_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [2]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [2] rfl
  have hbm : IntBndsHold bm_5 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 2 (Var.partIndex 192 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have hi_0 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_1 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_351) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_2 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_352) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_0 hi_1
  have hi_3 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_4 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_354) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_5 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_355) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_3 hi_4
  have hi_6 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_7 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_356) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_8 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_357) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_6 hi_7
  have hi_9 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_10 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_358) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_11 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_359) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_9 hi_10
  have hi_12 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_360) := rule_infOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hi_13 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_361) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hi_11 hi_12
  have hi_14 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_362) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_8 hi_13
  have hi_15 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_363) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_5 hi_14
  have hi_16 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [2]) M0 .fp32 (t_364) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_2 hi_15
  exact hi_16

private theorem fdef_inf_3_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 fd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) := (EnvGlobalAgree.refl env0).envAtIndices _ tv kv rfl [3]
  have hreads : summary.ReadsWithinList fd_0.reads (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 := hdreads.2.1 _ (List.Mem.head _) tv kv [3] rfl
  have hbm : IntBndsHold bm_6 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) := IntBndsHold_envAtIndices_one_tid hbm0 fd_0.depth tv kv 3 (Var.partIndex 192 0) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have hi_0 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_1 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_351) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_2 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_352) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_0 hi_1
  have hi_3 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_4 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_354) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_5 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_355) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_3 hi_4
  have hi_6 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_7 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_356) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_8 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_357) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_6 hi_7
  have hi_9 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (SymTerm.const 4286578688) := rule_infConstNegInf
  have hi_10 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_358) := rule_inf_readOf_initCell (ρ := { lo := ({ num := (-242712), den := 5, den_nz := by decide, reduced := by decide } : ℚ), hi := 9228, negInf := true }) hruns hdreads hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (List.Mem.head _) rfl rfl rfl rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hi_11 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_359) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_9 hi_10
  have hi_12 : i_0.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_360) := rule_infOpaque rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hi_13 : i_1.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_361) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hi_11 hi_12
  have hi_14 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_362) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_8 hi_13
  have hi_15 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_363) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_5 hi_14
  have hi_16 : i_2.Holds unspecified (envAtIndices env0 fd_0.depth tv kv [Var.partIndex 192 0] [3]) M0 .fp32 (t_364) := rule_infSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) hi_2 hi_15
  exact hi_16

private theorem lse_0_msafe_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {t : ℤ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env) (ht0 : 0 ≤ t) (ht1 : t < (summary.ntid : ℤ)) :
    BasesHold lse_0_bases (⟨(-3335808327509607), (-36)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t ∧
    MSafeHolds true lse_0_bases (⟨(-3335808327509607), (-36)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t lse_0_mKeys (t_279) (t_280) := by
  have ht31 : t < 2 ^ 31 := by have : (summary.ntid : ℤ) ≤ 2 ^ 31 := (by decide); omega
  have hbm0_env0 : IntBndsHold bm_0 env0 := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)
  have hfs0_env0 : AffFactsHold fs_0 env0 M0 := AffFactsHold_nil env0 M0
  have _ := hbm0_env0; have _ := hfs0_env0
  have hBases : BasesHold lse_0_bases (⟨(-3335808327509607), (-36)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t := by
    refine ⟨(CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))), (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))), fun b hb => ?_⟩
    simp only [lse_0_bases, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · refine ⟨(CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))), (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun g hg => ?_⟩
      have hwx := warpXor_lt_ntid (ntid := summary.ntid) (by decide) ht0 ht1 hg
      have hagreeW : EnvGlobalAgree env0 (envSetTid env (warpXor t g)) := hagree.envSetTid (warpXor t g)
      have hbmEnv : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil _)
      have hbmWt : IntBndsHold bm_1 (envSetTid env (warpXor t g)) := IntBndsHold_envSetTid hbmEnv hwx.1 (by omega)
      have hfsW : AffFactsHold fs_0 (envSetTid env (warpXor t g)) M0 := AffFactsHold_nil _ M0
      have _ := hbmWt; have _ := hfsW
      have hi_0 : i_2.Holds unspecified (envSetTid env (warpXor t g)) M0 .fp32 (t_112) := rule_inf_familyReadOf_constIdx_bounded hruns hagreeW (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbmWt .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => fdef_inf_0_holds hisa hparams hruns hdreads hbm0_env0 hfs0_env0 tv kv ht.1 ht.2)
      exact rule_infWeaken (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))) hi_0
    · refine ⟨(CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))), (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun g hg => ?_⟩
      have hwx := warpXor_lt_ntid (ntid := summary.ntid) (by decide) ht0 ht1 hg
      have hagreeW : EnvGlobalAgree env0 (envSetTid env (warpXor t g)) := hagree.envSetTid (warpXor t g)
      have hbmEnv : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil _)
      have hbmWt : IntBndsHold bm_1 (envSetTid env (warpXor t g)) := IntBndsHold_envSetTid hbmEnv hwx.1 (by omega)
      have hfsW : AffFactsHold fs_0 (envSetTid env (warpXor t g)) M0 := AffFactsHold_nil _ M0
      have _ := hbmWt; have _ := hfsW
      have hi_0 : i_2.Holds unspecified (envSetTid env (warpXor t g)) M0 .fp32 (t_113) := rule_inf_familyReadOf_constIdx_bounded hruns hagreeW (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbmWt .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => fdef_inf_1_holds hisa hparams hruns hdreads hbm0_env0 hfs0_env0 tv kv ht.1 ht.2)
      exact rule_infWeaken (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))) hi_0
    · refine ⟨(CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))), fun g hg => ?_⟩
      have hwx := warpXor_lt_ntid (ntid := summary.ntid) (by decide) ht0 ht1 hg
      have hagreeW : EnvGlobalAgree env0 (envSetTid env (warpXor t g)) := hagree.envSetTid (warpXor t g)
      have hbmEnv : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil _)
      have hbmWt : IntBndsHold bm_1 (envSetTid env (warpXor t g)) := IntBndsHold_envSetTid hbmEnv hwx.1 (by omega)
      have hfsW : AffFactsHold fs_0 (envSetTid env (warpXor t g)) M0 := AffFactsHold_nil _ M0
      have _ := hbmWt; have _ := hfsW
      have hi_0 : i_2.Holds unspecified (envSetTid env (warpXor t g)) M0 .fp32 (t_114) := rule_inf_familyReadOf_constIdx_bounded hruns hagreeW (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))) rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbmWt .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => fdef_inf_2_holds hisa hparams hruns hdreads hbm0_env0 hfs0_env0 tv kv ht.1 ht.2)
      exact rule_infWeaken (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))) hi_0
    · refine ⟨(CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))), (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))), fun g hg => ?_⟩
      have hwx := warpXor_lt_ntid (ntid := summary.ntid) (by decide) ht0 ht1 hg
      have hagreeW : EnvGlobalAgree env0 (envSetTid env (warpXor t g)) := hagree.envSetTid (warpXor t g)
      have hbmEnv : IntBndsHold bm_0 env := IntBndsHold_summaryBnds (hparams.of_agree hagree) (IntBndsHold_nil _)
      have hbmWt : IntBndsHold bm_1 (envSetTid env (warpXor t g)) := IntBndsHold_envSetTid hbmEnv hwx.1 (by omega)
      have hfsW : AffFactsHold fs_0 (envSetTid env (warpXor t g)) M0 := AffFactsHold_nil _ M0
      have _ := hbmWt; have _ := hfsW
      have hi_0 : i_2.Holds unspecified (envSetTid env (warpXor t g)) M0 .fp32 (t_115) := rule_inf_familyReadOf_constIdx_bounded hruns hagreeW (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))) rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbmWt .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => fdef_inf_3_holds hisa hparams hruns hdreads hbm0_env0 hfs0_env0 tv kv ht.1 ht.2)
      exact rule_infWeaken (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))) hi_0
  have hp_0 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_1 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_2 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_3 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_4 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_5 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_6 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_7 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_8 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_9 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_10 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_11 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_12 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_13 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_14 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_15 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_16 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_17 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_18 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_19 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_20 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_21 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_22 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_23 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_24 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_25 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_26 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_27 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_28 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_29 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hp_30 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hp_31 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))
  have hmx_0 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_0
  have hmx_1 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_0
  have hmx_2 := rule_maxNode_max hmx_0 hmx_1
  have hmx_3 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_0
  have hmx_4 := rule_maxNode_max hmx_2 hmx_3
  have hmx_5 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_0
  have hmx_6 := rule_maxNode_max hmx_4 hmx_5
  have hmx_7 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_1
  have hmx_8 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_1
  have hmx_9 := rule_maxNode_max hmx_7 hmx_8
  have hmx_10 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_1
  have hmx_11 := rule_maxNode_max hmx_9 hmx_10
  have hmx_12 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_1
  have hmx_13 := rule_maxNode_max hmx_11 hmx_12
  have hmx_14 := rule_maxNode_max hmx_6 hmx_13
  have hmx_15 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_2
  have hmx_16 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_2
  have hmx_17 := rule_maxNode_max hmx_15 hmx_16
  have hmx_18 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_2
  have hmx_19 := rule_maxNode_max hmx_17 hmx_18
  have hmx_20 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_2
  have hmx_21 := rule_maxNode_max hmx_19 hmx_20
  have hmx_22 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_3
  have hmx_23 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_3
  have hmx_24 := rule_maxNode_max hmx_22 hmx_23
  have hmx_25 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_3
  have hmx_26 := rule_maxNode_max hmx_24 hmx_25
  have hmx_27 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_3
  have hmx_28 := rule_maxNode_max hmx_26 hmx_27
  have hmx_29 := rule_maxNode_max hmx_21 hmx_28
  have hmx_30 := rule_maxNode_max hmx_14 hmx_29
  have hmx_31 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_4
  have hmx_32 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_4
  have hmx_33 := rule_maxNode_max hmx_31 hmx_32
  have hmx_34 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_4
  have hmx_35 := rule_maxNode_max hmx_33 hmx_34
  have hmx_36 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_4
  have hmx_37 := rule_maxNode_max hmx_35 hmx_36
  have hmx_38 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_5
  have hmx_39 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_5
  have hmx_40 := rule_maxNode_max hmx_38 hmx_39
  have hmx_41 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_5
  have hmx_42 := rule_maxNode_max hmx_40 hmx_41
  have hmx_43 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_5
  have hmx_44 := rule_maxNode_max hmx_42 hmx_43
  have hmx_45 := rule_maxNode_max hmx_37 hmx_44
  have hmx_46 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_6
  have hmx_47 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_6
  have hmx_48 := rule_maxNode_max hmx_46 hmx_47
  have hmx_49 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_6
  have hmx_50 := rule_maxNode_max hmx_48 hmx_49
  have hmx_51 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_6
  have hmx_52 := rule_maxNode_max hmx_50 hmx_51
  have hmx_53 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_7
  have hmx_54 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_7
  have hmx_55 := rule_maxNode_max hmx_53 hmx_54
  have hmx_56 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_7
  have hmx_57 := rule_maxNode_max hmx_55 hmx_56
  have hmx_58 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_7
  have hmx_59 := rule_maxNode_max hmx_57 hmx_58
  have hmx_60 := rule_maxNode_max hmx_52 hmx_59
  have hmx_61 := rule_maxNode_max hmx_45 hmx_60
  have hmx_62 := rule_maxNode_max hmx_30 hmx_61
  have hmx_63 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_8
  have hmx_64 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_8
  have hmx_65 := rule_maxNode_max hmx_63 hmx_64
  have hmx_66 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_8
  have hmx_67 := rule_maxNode_max hmx_65 hmx_66
  have hmx_68 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_8
  have hmx_69 := rule_maxNode_max hmx_67 hmx_68
  have hmx_70 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_9
  have hmx_71 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_9
  have hmx_72 := rule_maxNode_max hmx_70 hmx_71
  have hmx_73 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_9
  have hmx_74 := rule_maxNode_max hmx_72 hmx_73
  have hmx_75 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_9
  have hmx_76 := rule_maxNode_max hmx_74 hmx_75
  have hmx_77 := rule_maxNode_max hmx_69 hmx_76
  have hmx_78 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_10
  have hmx_79 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_10
  have hmx_80 := rule_maxNode_max hmx_78 hmx_79
  have hmx_81 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_10
  have hmx_82 := rule_maxNode_max hmx_80 hmx_81
  have hmx_83 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_10
  have hmx_84 := rule_maxNode_max hmx_82 hmx_83
  have hmx_85 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_11
  have hmx_86 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_11
  have hmx_87 := rule_maxNode_max hmx_85 hmx_86
  have hmx_88 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_11
  have hmx_89 := rule_maxNode_max hmx_87 hmx_88
  have hmx_90 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_11
  have hmx_91 := rule_maxNode_max hmx_89 hmx_90
  have hmx_92 := rule_maxNode_max hmx_84 hmx_91
  have hmx_93 := rule_maxNode_max hmx_77 hmx_92
  have hmx_94 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_12
  have hmx_95 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_12
  have hmx_96 := rule_maxNode_max hmx_94 hmx_95
  have hmx_97 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_12
  have hmx_98 := rule_maxNode_max hmx_96 hmx_97
  have hmx_99 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_12
  have hmx_100 := rule_maxNode_max hmx_98 hmx_99
  have hmx_101 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_13
  have hmx_102 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_13
  have hmx_103 := rule_maxNode_max hmx_101 hmx_102
  have hmx_104 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_13
  have hmx_105 := rule_maxNode_max hmx_103 hmx_104
  have hmx_106 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_13
  have hmx_107 := rule_maxNode_max hmx_105 hmx_106
  have hmx_108 := rule_maxNode_max hmx_100 hmx_107
  have hmx_109 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_14
  have hmx_110 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_14
  have hmx_111 := rule_maxNode_max hmx_109 hmx_110
  have hmx_112 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_14
  have hmx_113 := rule_maxNode_max hmx_111 hmx_112
  have hmx_114 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_14
  have hmx_115 := rule_maxNode_max hmx_113 hmx_114
  have hmx_116 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_15
  have hmx_117 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_15
  have hmx_118 := rule_maxNode_max hmx_116 hmx_117
  have hmx_119 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_15
  have hmx_120 := rule_maxNode_max hmx_118 hmx_119
  have hmx_121 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_15
  have hmx_122 := rule_maxNode_max hmx_120 hmx_121
  have hmx_123 := rule_maxNode_max hmx_115 hmx_122
  have hmx_124 := rule_maxNode_max hmx_108 hmx_123
  have hmx_125 := rule_maxNode_max hmx_93 hmx_124
  have hmx_126 := rule_maxNode_max hmx_62 hmx_125
  have hmx_127 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_16
  have hmx_128 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_16
  have hmx_129 := rule_maxNode_max hmx_127 hmx_128
  have hmx_130 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_16
  have hmx_131 := rule_maxNode_max hmx_129 hmx_130
  have hmx_132 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_16
  have hmx_133 := rule_maxNode_max hmx_131 hmx_132
  have hmx_134 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_17
  have hmx_135 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_17
  have hmx_136 := rule_maxNode_max hmx_134 hmx_135
  have hmx_137 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_17
  have hmx_138 := rule_maxNode_max hmx_136 hmx_137
  have hmx_139 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_17
  have hmx_140 := rule_maxNode_max hmx_138 hmx_139
  have hmx_141 := rule_maxNode_max hmx_133 hmx_140
  have hmx_142 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_18
  have hmx_143 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_18
  have hmx_144 := rule_maxNode_max hmx_142 hmx_143
  have hmx_145 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_18
  have hmx_146 := rule_maxNode_max hmx_144 hmx_145
  have hmx_147 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_18
  have hmx_148 := rule_maxNode_max hmx_146 hmx_147
  have hmx_149 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_19
  have hmx_150 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_19
  have hmx_151 := rule_maxNode_max hmx_149 hmx_150
  have hmx_152 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_19
  have hmx_153 := rule_maxNode_max hmx_151 hmx_152
  have hmx_154 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_19
  have hmx_155 := rule_maxNode_max hmx_153 hmx_154
  have hmx_156 := rule_maxNode_max hmx_148 hmx_155
  have hmx_157 := rule_maxNode_max hmx_141 hmx_156
  have hmx_158 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_20
  have hmx_159 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_20
  have hmx_160 := rule_maxNode_max hmx_158 hmx_159
  have hmx_161 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_20
  have hmx_162 := rule_maxNode_max hmx_160 hmx_161
  have hmx_163 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_20
  have hmx_164 := rule_maxNode_max hmx_162 hmx_163
  have hmx_165 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_21
  have hmx_166 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_21
  have hmx_167 := rule_maxNode_max hmx_165 hmx_166
  have hmx_168 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_21
  have hmx_169 := rule_maxNode_max hmx_167 hmx_168
  have hmx_170 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_21
  have hmx_171 := rule_maxNode_max hmx_169 hmx_170
  have hmx_172 := rule_maxNode_max hmx_164 hmx_171
  have hmx_173 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_22
  have hmx_174 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_22
  have hmx_175 := rule_maxNode_max hmx_173 hmx_174
  have hmx_176 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_22
  have hmx_177 := rule_maxNode_max hmx_175 hmx_176
  have hmx_178 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_22
  have hmx_179 := rule_maxNode_max hmx_177 hmx_178
  have hmx_180 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_23
  have hmx_181 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_23
  have hmx_182 := rule_maxNode_max hmx_180 hmx_181
  have hmx_183 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_23
  have hmx_184 := rule_maxNode_max hmx_182 hmx_183
  have hmx_185 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_23
  have hmx_186 := rule_maxNode_max hmx_184 hmx_185
  have hmx_187 := rule_maxNode_max hmx_179 hmx_186
  have hmx_188 := rule_maxNode_max hmx_172 hmx_187
  have hmx_189 := rule_maxNode_max hmx_157 hmx_188
  have hmx_190 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_24
  have hmx_191 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_24
  have hmx_192 := rule_maxNode_max hmx_190 hmx_191
  have hmx_193 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_24
  have hmx_194 := rule_maxNode_max hmx_192 hmx_193
  have hmx_195 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_24
  have hmx_196 := rule_maxNode_max hmx_194 hmx_195
  have hmx_197 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_25
  have hmx_198 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_25
  have hmx_199 := rule_maxNode_max hmx_197 hmx_198
  have hmx_200 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_25
  have hmx_201 := rule_maxNode_max hmx_199 hmx_200
  have hmx_202 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_25
  have hmx_203 := rule_maxNode_max hmx_201 hmx_202
  have hmx_204 := rule_maxNode_max hmx_196 hmx_203
  have hmx_205 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_26
  have hmx_206 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_26
  have hmx_207 := rule_maxNode_max hmx_205 hmx_206
  have hmx_208 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_26
  have hmx_209 := rule_maxNode_max hmx_207 hmx_208
  have hmx_210 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_26
  have hmx_211 := rule_maxNode_max hmx_209 hmx_210
  have hmx_212 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_27
  have hmx_213 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_27
  have hmx_214 := rule_maxNode_max hmx_212 hmx_213
  have hmx_215 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_27
  have hmx_216 := rule_maxNode_max hmx_214 hmx_215
  have hmx_217 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_27
  have hmx_218 := rule_maxNode_max hmx_216 hmx_217
  have hmx_219 := rule_maxNode_max hmx_211 hmx_218
  have hmx_220 := rule_maxNode_max hmx_204 hmx_219
  have hmx_221 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_28
  have hmx_222 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_28
  have hmx_223 := rule_maxNode_max hmx_221 hmx_222
  have hmx_224 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_28
  have hmx_225 := rule_maxNode_max hmx_223 hmx_224
  have hmx_226 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_28
  have hmx_227 := rule_maxNode_max hmx_225 hmx_226
  have hmx_228 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_29
  have hmx_229 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_29
  have hmx_230 := rule_maxNode_max hmx_228 hmx_229
  have hmx_231 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_29
  have hmx_232 := rule_maxNode_max hmx_230 hmx_231
  have hmx_233 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_29
  have hmx_234 := rule_maxNode_max hmx_232 hmx_233
  have hmx_235 := rule_maxNode_max hmx_227 hmx_234
  have hmx_236 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_30
  have hmx_237 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_30
  have hmx_238 := rule_maxNode_max hmx_236 hmx_237
  have hmx_239 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_30
  have hmx_240 := rule_maxNode_max hmx_238 hmx_239
  have hmx_241 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_30
  have hmx_242 := rule_maxNode_max hmx_240 hmx_241
  have hmx_243 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 0) (nat_lt_of_blt rfl) hp_31
  have hmx_244 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 1) (nat_lt_of_blt rfl) hp_31
  have hmx_245 := rule_maxNode_max hmx_243 hmx_244
  have hmx_246 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 2) (nat_lt_of_blt rfl) hp_31
  have hmx_247 := rule_maxNode_max hmx_245 hmx_246
  have hmx_248 := rule_maxNode_leaf (ftz := true) ht0 ht31 hBases (r := 3) (nat_lt_of_blt rfl) hp_31
  have hmx_249 := rule_maxNode_max hmx_247 hmx_248
  have hmx_250 := rule_maxNode_max hmx_242 hmx_249
  have hmx_251 := rule_maxNode_max hmx_235 hmx_250
  have hmx_252 := rule_maxNode_max hmx_220 hmx_251
  have hmx_253 := rule_maxNode_max hmx_189 hmx_252
  have hmx_254 := rule_maxNode_max hmx_126 hmx_253
  exact ⟨hBases, rule_mSafe_of_max (mKeys := lse_0_mKeys) (by decide) hmx_254⟩

private theorem lse_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} {t : ℤ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env) (ht0 : 0 ≤ t) (ht1 : t < (summary.ntid : ℤ))
    (htid : env .tid = some (.int t)) :
    BasesHold lse_0_bases (⟨(-3335808327509607), (-36)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t ∧
    LseBoundRel lse_0_bases (⟨(-3335808327509607), (-36)⟩ : Dy) (⟨2307, 2⟩ : Dy) unspecified env M0 t lse_0_mKeys d_2 (t_313) := by
  have ht31 : t < 2 ^ 31 := by have : (summary.ntid : ℤ) ≤ 2 ^ 31 := (by decide); omega
  obtain ⟨hBases, hMSafe⟩ := lse_0_msafe_holds hisa hparams hruns hdreads hagree ht0 ht1
  have hDeltaSmall := (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))
  have hSz17 := (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
  have hMMask := (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_61 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_62 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_63 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_64 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_65 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_66 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_67 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_68 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_69 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_70 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_71 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_72 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_73 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_74 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_75 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_76 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_77 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_78 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_79 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_80 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_81 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_82 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_83 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_84 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_85 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_86 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok))))))))
  have hp_87 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_88 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))))
  have hp_89 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))
  have hp_90 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))
  have hp_91 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))
  have hp_0 := beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))
  have hms_0 := rule_mSafe_self ht0 htid hMSafe
  have hms_1 := rule_mSafe_perm ht0 ht31 htid hp_61 (keys_xor_closed_of_fullMask hMMask (g := 16) (nat_lt_of_blt rfl)) hMSafe
  have hms_2 := rule_mSafe_perm ht0 ht31 htid hp_62 (keys_xor_closed_of_fullMask hMMask (g := 8) (nat_lt_of_blt rfl)) hMSafe
  have hms_3 := rule_mSafe_perm ht0 ht31 htid hp_63 (keys_xor_closed_of_fullMask hMMask (g := 24) (nat_lt_of_blt rfl)) hMSafe
  have hms_4 := rule_mSafe_perm ht0 ht31 htid hp_64 (keys_xor_closed_of_fullMask hMMask (g := 4) (nat_lt_of_blt rfl)) hMSafe
  have hms_5 := rule_mSafe_perm ht0 ht31 htid hp_65 (keys_xor_closed_of_fullMask hMMask (g := 20) (nat_lt_of_blt rfl)) hMSafe
  have hms_6 := rule_mSafe_perm ht0 ht31 htid hp_66 (keys_xor_closed_of_fullMask hMMask (g := 12) (nat_lt_of_blt rfl)) hMSafe
  have hms_7 := rule_mSafe_perm ht0 ht31 htid hp_67 (keys_xor_closed_of_fullMask hMMask (g := 28) (nat_lt_of_blt rfl)) hMSafe
  have hms_8 := rule_mSafe_perm ht0 ht31 htid hp_68 (keys_xor_closed_of_fullMask hMMask (g := 2) (nat_lt_of_blt rfl)) hMSafe
  have hms_9 := rule_mSafe_perm ht0 ht31 htid hp_69 (keys_xor_closed_of_fullMask hMMask (g := 18) (nat_lt_of_blt rfl)) hMSafe
  have hms_10 := rule_mSafe_perm ht0 ht31 htid hp_70 (keys_xor_closed_of_fullMask hMMask (g := 10) (nat_lt_of_blt rfl)) hMSafe
  have hms_11 := rule_mSafe_perm ht0 ht31 htid hp_71 (keys_xor_closed_of_fullMask hMMask (g := 26) (nat_lt_of_blt rfl)) hMSafe
  have hms_12 := rule_mSafe_perm ht0 ht31 htid hp_72 (keys_xor_closed_of_fullMask hMMask (g := 6) (nat_lt_of_blt rfl)) hMSafe
  have hms_13 := rule_mSafe_perm ht0 ht31 htid hp_73 (keys_xor_closed_of_fullMask hMMask (g := 22) (nat_lt_of_blt rfl)) hMSafe
  have hms_14 := rule_mSafe_perm ht0 ht31 htid hp_74 (keys_xor_closed_of_fullMask hMMask (g := 14) (nat_lt_of_blt rfl)) hMSafe
  have hms_15 := rule_mSafe_perm ht0 ht31 htid hp_75 (keys_xor_closed_of_fullMask hMMask (g := 30) (nat_lt_of_blt rfl)) hMSafe
  have hms_16 := rule_mSafe_perm ht0 ht31 htid hp_76 (keys_xor_closed_of_fullMask hMMask (g := 1) (nat_lt_of_blt rfl)) hMSafe
  have hms_17 := rule_mSafe_perm ht0 ht31 htid hp_77 (keys_xor_closed_of_fullMask hMMask (g := 17) (nat_lt_of_blt rfl)) hMSafe
  have hms_18 := rule_mSafe_perm ht0 ht31 htid hp_78 (keys_xor_closed_of_fullMask hMMask (g := 9) (nat_lt_of_blt rfl)) hMSafe
  have hms_19 := rule_mSafe_perm ht0 ht31 htid hp_79 (keys_xor_closed_of_fullMask hMMask (g := 25) (nat_lt_of_blt rfl)) hMSafe
  have hms_20 := rule_mSafe_perm ht0 ht31 htid hp_80 (keys_xor_closed_of_fullMask hMMask (g := 5) (nat_lt_of_blt rfl)) hMSafe
  have hms_21 := rule_mSafe_perm ht0 ht31 htid hp_81 (keys_xor_closed_of_fullMask hMMask (g := 21) (nat_lt_of_blt rfl)) hMSafe
  have hms_22 := rule_mSafe_perm ht0 ht31 htid hp_82 (keys_xor_closed_of_fullMask hMMask (g := 13) (nat_lt_of_blt rfl)) hMSafe
  have hms_23 := rule_mSafe_perm ht0 ht31 htid hp_83 (keys_xor_closed_of_fullMask hMMask (g := 29) (nat_lt_of_blt rfl)) hMSafe
  have hms_24 := rule_mSafe_perm ht0 ht31 htid hp_84 (keys_xor_closed_of_fullMask hMMask (g := 3) (nat_lt_of_blt rfl)) hMSafe
  have hms_25 := rule_mSafe_perm ht0 ht31 htid hp_85 (keys_xor_closed_of_fullMask hMMask (g := 19) (nat_lt_of_blt rfl)) hMSafe
  have hms_26 := rule_mSafe_perm ht0 ht31 htid hp_86 (keys_xor_closed_of_fullMask hMMask (g := 11) (nat_lt_of_blt rfl)) hMSafe
  have hms_27 := rule_mSafe_perm ht0 ht31 htid hp_87 (keys_xor_closed_of_fullMask hMMask (g := 27) (nat_lt_of_blt rfl)) hMSafe
  have hms_28 := rule_mSafe_perm ht0 ht31 htid hp_88 (keys_xor_closed_of_fullMask hMMask (g := 7) (nat_lt_of_blt rfl)) hMSafe
  have hms_29 := rule_mSafe_perm ht0 ht31 htid hp_89 (keys_xor_closed_of_fullMask hMMask (g := 23) (nat_lt_of_blt rfl)) hMSafe
  have hms_30 := rule_mSafe_perm ht0 ht31 htid hp_90 (keys_xor_closed_of_fullMask hMMask (g := 15) (nat_lt_of_blt rfl)) hMSafe
  have hms_31 := rule_mSafe_perm ht0 ht31 htid hp_91 (keys_xor_closed_of_fullMask hMMask (g := 31) (nat_lt_of_blt rfl)) hMSafe
  have hsm_0 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_0 (keys_contains_of_fullMask hMMask (m := 0) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_0 (constRight := true)
  have hsm_1 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_0 (keys_contains_of_fullMask hMMask (m := 0) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_0 (constRight := true)
  have hsm_2 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_0 hsm_1
  have hsm_3 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_0 (keys_contains_of_fullMask hMMask (m := 0) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_0 (constRight := true)
  have hsm_4 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_2 hsm_3
  have hsm_5 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_0 (keys_contains_of_fullMask hMMask (m := 0) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_0 (constRight := true)
  have hsm_6 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_4 hsm_5
  have hsm_7 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_61 (keys_contains_of_fullMask hMMask (m := 16) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_1 (constRight := true)
  have hsm_8 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_61 (keys_contains_of_fullMask hMMask (m := 16) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_1 (constRight := true)
  have hsm_9 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_7 hsm_8
  have hsm_10 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_61 (keys_contains_of_fullMask hMMask (m := 16) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_1 (constRight := true)
  have hsm_11 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_9 hsm_10
  have hsm_12 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_61 (keys_contains_of_fullMask hMMask (m := 16) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_1 (constRight := true)
  have hsm_13 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_11 hsm_12
  have hsm_14 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_6 hsm_13
  have hsm_15 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_62 (keys_contains_of_fullMask hMMask (m := 8) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_2 (constRight := true)
  have hsm_16 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_62 (keys_contains_of_fullMask hMMask (m := 8) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_2 (constRight := true)
  have hsm_17 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_15 hsm_16
  have hsm_18 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_62 (keys_contains_of_fullMask hMMask (m := 8) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_2 (constRight := true)
  have hsm_19 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_17 hsm_18
  have hsm_20 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_62 (keys_contains_of_fullMask hMMask (m := 8) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_2 (constRight := true)
  have hsm_21 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_19 hsm_20
  have hsm_22 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_63 (keys_contains_of_fullMask hMMask (m := 24) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_3 (constRight := true)
  have hsm_23 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_63 (keys_contains_of_fullMask hMMask (m := 24) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_3 (constRight := true)
  have hsm_24 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_22 hsm_23
  have hsm_25 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_63 (keys_contains_of_fullMask hMMask (m := 24) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_3 (constRight := true)
  have hsm_26 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_24 hsm_25
  have hsm_27 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_63 (keys_contains_of_fullMask hMMask (m := 24) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_3 (constRight := true)
  have hsm_28 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_26 hsm_27
  have hsm_29 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_21 hsm_28
  have hsm_30 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_14 hsm_29
  have hsm_31 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_64 (keys_contains_of_fullMask hMMask (m := 4) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_4 (constRight := true)
  have hsm_32 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_64 (keys_contains_of_fullMask hMMask (m := 4) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_4 (constRight := true)
  have hsm_33 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_31 hsm_32
  have hsm_34 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_64 (keys_contains_of_fullMask hMMask (m := 4) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_4 (constRight := true)
  have hsm_35 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_33 hsm_34
  have hsm_36 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_64 (keys_contains_of_fullMask hMMask (m := 4) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_4 (constRight := true)
  have hsm_37 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_35 hsm_36
  have hsm_38 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_65 (keys_contains_of_fullMask hMMask (m := 20) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_5 (constRight := true)
  have hsm_39 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_65 (keys_contains_of_fullMask hMMask (m := 20) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_5 (constRight := true)
  have hsm_40 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_38 hsm_39
  have hsm_41 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_65 (keys_contains_of_fullMask hMMask (m := 20) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_5 (constRight := true)
  have hsm_42 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_40 hsm_41
  have hsm_43 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_65 (keys_contains_of_fullMask hMMask (m := 20) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_5 (constRight := true)
  have hsm_44 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_42 hsm_43
  have hsm_45 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_37 hsm_44
  have hsm_46 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_66 (keys_contains_of_fullMask hMMask (m := 12) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_6 (constRight := true)
  have hsm_47 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_66 (keys_contains_of_fullMask hMMask (m := 12) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_6 (constRight := true)
  have hsm_48 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_46 hsm_47
  have hsm_49 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_66 (keys_contains_of_fullMask hMMask (m := 12) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_6 (constRight := true)
  have hsm_50 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_48 hsm_49
  have hsm_51 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_66 (keys_contains_of_fullMask hMMask (m := 12) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_6 (constRight := true)
  have hsm_52 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_50 hsm_51
  have hsm_53 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_67 (keys_contains_of_fullMask hMMask (m := 28) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_7 (constRight := true)
  have hsm_54 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_67 (keys_contains_of_fullMask hMMask (m := 28) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_7 (constRight := true)
  have hsm_55 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_53 hsm_54
  have hsm_56 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_67 (keys_contains_of_fullMask hMMask (m := 28) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_7 (constRight := true)
  have hsm_57 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_55 hsm_56
  have hsm_58 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_67 (keys_contains_of_fullMask hMMask (m := 28) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_7 (constRight := true)
  have hsm_59 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_57 hsm_58
  have hsm_60 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_52 hsm_59
  have hsm_61 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_45 hsm_60
  have hsm_62 := rule_sumNode_add_of (dOut := 6) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_30 hsm_61
  have hsm_63 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_68 (keys_contains_of_fullMask hMMask (m := 2) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_8 (constRight := true)
  have hsm_64 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_68 (keys_contains_of_fullMask hMMask (m := 2) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_8 (constRight := true)
  have hsm_65 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_63 hsm_64
  have hsm_66 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_68 (keys_contains_of_fullMask hMMask (m := 2) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_8 (constRight := true)
  have hsm_67 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_65 hsm_66
  have hsm_68 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_68 (keys_contains_of_fullMask hMMask (m := 2) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_8 (constRight := true)
  have hsm_69 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_67 hsm_68
  have hsm_70 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_69 (keys_contains_of_fullMask hMMask (m := 18) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_9 (constRight := true)
  have hsm_71 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_69 (keys_contains_of_fullMask hMMask (m := 18) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_9 (constRight := true)
  have hsm_72 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_70 hsm_71
  have hsm_73 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_69 (keys_contains_of_fullMask hMMask (m := 18) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_9 (constRight := true)
  have hsm_74 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_72 hsm_73
  have hsm_75 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_69 (keys_contains_of_fullMask hMMask (m := 18) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_9 (constRight := true)
  have hsm_76 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_74 hsm_75
  have hsm_77 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_69 hsm_76
  have hsm_78 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_70 (keys_contains_of_fullMask hMMask (m := 10) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_10 (constRight := true)
  have hsm_79 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_70 (keys_contains_of_fullMask hMMask (m := 10) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_10 (constRight := true)
  have hsm_80 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_78 hsm_79
  have hsm_81 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_70 (keys_contains_of_fullMask hMMask (m := 10) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_10 (constRight := true)
  have hsm_82 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_80 hsm_81
  have hsm_83 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_70 (keys_contains_of_fullMask hMMask (m := 10) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_10 (constRight := true)
  have hsm_84 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_82 hsm_83
  have hsm_85 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_71 (keys_contains_of_fullMask hMMask (m := 26) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_11 (constRight := true)
  have hsm_86 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_71 (keys_contains_of_fullMask hMMask (m := 26) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_11 (constRight := true)
  have hsm_87 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_85 hsm_86
  have hsm_88 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_71 (keys_contains_of_fullMask hMMask (m := 26) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_11 (constRight := true)
  have hsm_89 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_87 hsm_88
  have hsm_90 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_71 (keys_contains_of_fullMask hMMask (m := 26) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_11 (constRight := true)
  have hsm_91 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_89 hsm_90
  have hsm_92 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_84 hsm_91
  have hsm_93 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_77 hsm_92
  have hsm_94 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_72 (keys_contains_of_fullMask hMMask (m := 6) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_12 (constRight := true)
  have hsm_95 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_72 (keys_contains_of_fullMask hMMask (m := 6) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_12 (constRight := true)
  have hsm_96 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_94 hsm_95
  have hsm_97 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_72 (keys_contains_of_fullMask hMMask (m := 6) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_12 (constRight := true)
  have hsm_98 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_96 hsm_97
  have hsm_99 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_72 (keys_contains_of_fullMask hMMask (m := 6) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_12 (constRight := true)
  have hsm_100 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_98 hsm_99
  have hsm_101 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_73 (keys_contains_of_fullMask hMMask (m := 22) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_13 (constRight := true)
  have hsm_102 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_73 (keys_contains_of_fullMask hMMask (m := 22) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_13 (constRight := true)
  have hsm_103 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_101 hsm_102
  have hsm_104 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_73 (keys_contains_of_fullMask hMMask (m := 22) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_13 (constRight := true)
  have hsm_105 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_103 hsm_104
  have hsm_106 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_73 (keys_contains_of_fullMask hMMask (m := 22) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_13 (constRight := true)
  have hsm_107 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_105 hsm_106
  have hsm_108 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_100 hsm_107
  have hsm_109 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_74 (keys_contains_of_fullMask hMMask (m := 14) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_14 (constRight := true)
  have hsm_110 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_74 (keys_contains_of_fullMask hMMask (m := 14) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_14 (constRight := true)
  have hsm_111 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_109 hsm_110
  have hsm_112 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_74 (keys_contains_of_fullMask hMMask (m := 14) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_14 (constRight := true)
  have hsm_113 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_111 hsm_112
  have hsm_114 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_74 (keys_contains_of_fullMask hMMask (m := 14) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_14 (constRight := true)
  have hsm_115 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_113 hsm_114
  have hsm_116 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_75 (keys_contains_of_fullMask hMMask (m := 30) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_15 (constRight := true)
  have hsm_117 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_75 (keys_contains_of_fullMask hMMask (m := 30) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_15 (constRight := true)
  have hsm_118 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_116 hsm_117
  have hsm_119 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_75 (keys_contains_of_fullMask hMMask (m := 30) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_15 (constRight := true)
  have hsm_120 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_118 hsm_119
  have hsm_121 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_75 (keys_contains_of_fullMask hMMask (m := 30) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_15 (constRight := true)
  have hsm_122 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_120 hsm_121
  have hsm_123 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_115 hsm_122
  have hsm_124 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_108 hsm_123
  have hsm_125 := rule_sumNode_add_of (dOut := 6) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_93 hsm_124
  have hsm_126 := rule_sumNode_add_of (dOut := 7) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_62 hsm_125
  have hsm_127 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_76 (keys_contains_of_fullMask hMMask (m := 1) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_16 (constRight := true)
  have hsm_128 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_76 (keys_contains_of_fullMask hMMask (m := 1) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_16 (constRight := true)
  have hsm_129 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_127 hsm_128
  have hsm_130 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_76 (keys_contains_of_fullMask hMMask (m := 1) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_16 (constRight := true)
  have hsm_131 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_129 hsm_130
  have hsm_132 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_76 (keys_contains_of_fullMask hMMask (m := 1) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_16 (constRight := true)
  have hsm_133 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_131 hsm_132
  have hsm_134 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_77 (keys_contains_of_fullMask hMMask (m := 17) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_17 (constRight := true)
  have hsm_135 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_77 (keys_contains_of_fullMask hMMask (m := 17) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_17 (constRight := true)
  have hsm_136 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_134 hsm_135
  have hsm_137 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_77 (keys_contains_of_fullMask hMMask (m := 17) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_17 (constRight := true)
  have hsm_138 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_136 hsm_137
  have hsm_139 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_77 (keys_contains_of_fullMask hMMask (m := 17) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_17 (constRight := true)
  have hsm_140 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_138 hsm_139
  have hsm_141 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_133 hsm_140
  have hsm_142 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_78 (keys_contains_of_fullMask hMMask (m := 9) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_18 (constRight := true)
  have hsm_143 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_78 (keys_contains_of_fullMask hMMask (m := 9) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_18 (constRight := true)
  have hsm_144 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_142 hsm_143
  have hsm_145 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_78 (keys_contains_of_fullMask hMMask (m := 9) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_18 (constRight := true)
  have hsm_146 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_144 hsm_145
  have hsm_147 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_78 (keys_contains_of_fullMask hMMask (m := 9) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_18 (constRight := true)
  have hsm_148 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_146 hsm_147
  have hsm_149 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_79 (keys_contains_of_fullMask hMMask (m := 25) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_19 (constRight := true)
  have hsm_150 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_79 (keys_contains_of_fullMask hMMask (m := 25) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_19 (constRight := true)
  have hsm_151 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_149 hsm_150
  have hsm_152 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_79 (keys_contains_of_fullMask hMMask (m := 25) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_19 (constRight := true)
  have hsm_153 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_151 hsm_152
  have hsm_154 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_79 (keys_contains_of_fullMask hMMask (m := 25) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_19 (constRight := true)
  have hsm_155 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_153 hsm_154
  have hsm_156 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_148 hsm_155
  have hsm_157 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_141 hsm_156
  have hsm_158 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_80 (keys_contains_of_fullMask hMMask (m := 5) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_20 (constRight := true)
  have hsm_159 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_80 (keys_contains_of_fullMask hMMask (m := 5) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_20 (constRight := true)
  have hsm_160 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_158 hsm_159
  have hsm_161 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_80 (keys_contains_of_fullMask hMMask (m := 5) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_20 (constRight := true)
  have hsm_162 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_160 hsm_161
  have hsm_163 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_80 (keys_contains_of_fullMask hMMask (m := 5) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_20 (constRight := true)
  have hsm_164 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_162 hsm_163
  have hsm_165 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_81 (keys_contains_of_fullMask hMMask (m := 21) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_21 (constRight := true)
  have hsm_166 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_81 (keys_contains_of_fullMask hMMask (m := 21) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_21 (constRight := true)
  have hsm_167 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_165 hsm_166
  have hsm_168 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_81 (keys_contains_of_fullMask hMMask (m := 21) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_21 (constRight := true)
  have hsm_169 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_167 hsm_168
  have hsm_170 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_81 (keys_contains_of_fullMask hMMask (m := 21) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_21 (constRight := true)
  have hsm_171 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_169 hsm_170
  have hsm_172 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_164 hsm_171
  have hsm_173 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_82 (keys_contains_of_fullMask hMMask (m := 13) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_22 (constRight := true)
  have hsm_174 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_82 (keys_contains_of_fullMask hMMask (m := 13) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_22 (constRight := true)
  have hsm_175 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_173 hsm_174
  have hsm_176 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_82 (keys_contains_of_fullMask hMMask (m := 13) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_22 (constRight := true)
  have hsm_177 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_175 hsm_176
  have hsm_178 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_82 (keys_contains_of_fullMask hMMask (m := 13) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_22 (constRight := true)
  have hsm_179 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_177 hsm_178
  have hsm_180 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_83 (keys_contains_of_fullMask hMMask (m := 29) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_23 (constRight := true)
  have hsm_181 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_83 (keys_contains_of_fullMask hMMask (m := 29) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_23 (constRight := true)
  have hsm_182 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_180 hsm_181
  have hsm_183 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_83 (keys_contains_of_fullMask hMMask (m := 29) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_23 (constRight := true)
  have hsm_184 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_182 hsm_183
  have hsm_185 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_83 (keys_contains_of_fullMask hMMask (m := 29) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_23 (constRight := true)
  have hsm_186 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_184 hsm_185
  have hsm_187 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_179 hsm_186
  have hsm_188 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_172 hsm_187
  have hsm_189 := rule_sumNode_add_of (dOut := 6) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_157 hsm_188
  have hsm_190 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_84 (keys_contains_of_fullMask hMMask (m := 3) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_24 (constRight := true)
  have hsm_191 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_84 (keys_contains_of_fullMask hMMask (m := 3) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_24 (constRight := true)
  have hsm_192 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_190 hsm_191
  have hsm_193 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_84 (keys_contains_of_fullMask hMMask (m := 3) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_24 (constRight := true)
  have hsm_194 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_192 hsm_193
  have hsm_195 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_84 (keys_contains_of_fullMask hMMask (m := 3) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_24 (constRight := true)
  have hsm_196 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_194 hsm_195
  have hsm_197 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_85 (keys_contains_of_fullMask hMMask (m := 19) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_25 (constRight := true)
  have hsm_198 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_85 (keys_contains_of_fullMask hMMask (m := 19) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_25 (constRight := true)
  have hsm_199 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_197 hsm_198
  have hsm_200 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_85 (keys_contains_of_fullMask hMMask (m := 19) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_25 (constRight := true)
  have hsm_201 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_199 hsm_200
  have hsm_202 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_85 (keys_contains_of_fullMask hMMask (m := 19) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_25 (constRight := true)
  have hsm_203 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_201 hsm_202
  have hsm_204 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_196 hsm_203
  have hsm_205 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_86 (keys_contains_of_fullMask hMMask (m := 11) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_26 (constRight := true)
  have hsm_206 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_86 (keys_contains_of_fullMask hMMask (m := 11) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_26 (constRight := true)
  have hsm_207 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_205 hsm_206
  have hsm_208 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_86 (keys_contains_of_fullMask hMMask (m := 11) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_26 (constRight := true)
  have hsm_209 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_207 hsm_208
  have hsm_210 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_86 (keys_contains_of_fullMask hMMask (m := 11) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_26 (constRight := true)
  have hsm_211 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_209 hsm_210
  have hsm_212 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_87 (keys_contains_of_fullMask hMMask (m := 27) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_27 (constRight := true)
  have hsm_213 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_87 (keys_contains_of_fullMask hMMask (m := 27) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_27 (constRight := true)
  have hsm_214 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_212 hsm_213
  have hsm_215 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_87 (keys_contains_of_fullMask hMMask (m := 27) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_27 (constRight := true)
  have hsm_216 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_214 hsm_215
  have hsm_217 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_87 (keys_contains_of_fullMask hMMask (m := 27) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_27 (constRight := true)
  have hsm_218 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_216 hsm_217
  have hsm_219 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_211 hsm_218
  have hsm_220 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_204 hsm_219
  have hsm_221 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_88 (keys_contains_of_fullMask hMMask (m := 7) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_28 (constRight := true)
  have hsm_222 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_88 (keys_contains_of_fullMask hMMask (m := 7) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_28 (constRight := true)
  have hsm_223 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_221 hsm_222
  have hsm_224 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_88 (keys_contains_of_fullMask hMMask (m := 7) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_28 (constRight := true)
  have hsm_225 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_223 hsm_224
  have hsm_226 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_88 (keys_contains_of_fullMask hMMask (m := 7) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_28 (constRight := true)
  have hsm_227 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_225 hsm_226
  have hsm_228 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_89 (keys_contains_of_fullMask hMMask (m := 23) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_29 (constRight := true)
  have hsm_229 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_89 (keys_contains_of_fullMask hMMask (m := 23) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_29 (constRight := true)
  have hsm_230 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_228 hsm_229
  have hsm_231 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_89 (keys_contains_of_fullMask hMMask (m := 23) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_29 (constRight := true)
  have hsm_232 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_230 hsm_231
  have hsm_233 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_89 (keys_contains_of_fullMask hMMask (m := 23) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_29 (constRight := true)
  have hsm_234 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_232 hsm_233
  have hsm_235 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_227 hsm_234
  have hsm_236 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_90 (keys_contains_of_fullMask hMMask (m := 15) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_30 (constRight := true)
  have hsm_237 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_90 (keys_contains_of_fullMask hMMask (m := 15) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_30 (constRight := true)
  have hsm_238 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_236 hsm_237
  have hsm_239 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_90 (keys_contains_of_fullMask hMMask (m := 15) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_30 (constRight := true)
  have hsm_240 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_238 hsm_239
  have hsm_241 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_90 (keys_contains_of_fullMask hMMask (m := 15) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_30 (constRight := true)
  have hsm_242 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_240 hsm_241
  have hsm_243 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 0) (nat_lt_of_blt rfl) hp_91 (keys_contains_of_fullMask hMMask (m := 31) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_31 (constRight := true)
  have hsm_244 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 1) (nat_lt_of_blt rfl) hp_91 (keys_contains_of_fullMask hMMask (m := 31) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_31 (constRight := true)
  have hsm_245 := rule_sumNode_add_of (dOut := 1) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_243 hsm_244
  have hsm_246 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 2) (nat_lt_of_blt rfl) hp_91 (keys_contains_of_fullMask hMMask (m := 31) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_31 (constRight := true)
  have hsm_247 := rule_sumNode_add_of (dOut := 2) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_245 hsm_246
  have hsm_248 := rule_sumNode_leaf hisa ht0 ht31 htid hBases hDeltaSmall (r := 3) (nat_lt_of_blt rfl) hp_91 (keys_contains_of_fullMask hMMask (m := 31) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) hms_31 (constRight := true)
  have hsm_249 := rule_sumNode_add_of (dOut := 3) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_247 hsm_248
  have hsm_250 := rule_sumNode_add_of (dOut := 4) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_242 hsm_249
  have hsm_251 := rule_sumNode_add_of (dOut := 5) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_235 hsm_250
  have hsm_252 := rule_sumNode_add_of (dOut := 6) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_220 hsm_251
  have hsm_253 := rule_sumNode_add_of (dOut := 7) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_189 hsm_252
  have hsm_254 := rule_sumNode_add_of (dOut := 8) hDeltaSmall hSz17 rfl rfl rfl rfl rfl hsm_126 hsm_253
  exact ⟨hBases, rule_lseTotal (sKeys := lse_0_sKeys) (log2Ceil := 7) (depth := 8) hisa (keys_cover_of_fullMask hMMask (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))) hSz17 (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hms_0 hsm_254⟩

private theorem rdef_dy_0_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    d_4.Holds unspecified (envAt env0 rd_9.depth tv kv) M0 .fp32 rd_9.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_9.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_9.reads (envAt env0 rd_9.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_9.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_9.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_9.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have h_0 : d_4.Holds unspecified (envAt env0 rd_9.depth tv kv) M0 .fp32 (t_314) := by
    have hlse := lse_0_holds hisa hparams hruns hdreads hagree ht1 (by have : (summary.ntid : ℤ) = 128 := rfl; omega) rfl
    exact rule_lseScale hisa ht1 (by omega) rfl hlse.1 (r := 0) (nat_lt_of_blt rfl) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) (keys_contains_of_fullMask (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (m := 0) (r := 0) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hlse.2 (constRight := true)
  exact h_0

private theorem rdef_dy_1_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    d_4.Holds unspecified (envAt env0 rd_10.depth tv kv) M0 .fp32 rd_10.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_10.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_10.reads (envAt env0 rd_10.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_10.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_10.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_10.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have h_0 : d_4.Holds unspecified (envAt env0 rd_10.depth tv kv) M0 .fp32 (t_315) := by
    have hlse := lse_0_holds hisa hparams hruns hdreads hagree ht1 (by have : (summary.ntid : ℤ) = 128 := rfl; omega) rfl
    exact rule_lseScale hisa ht1 (by omega) rfl hlse.1 (r := 1) (nat_lt_of_blt rfl) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) (keys_contains_of_fullMask (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (m := 0) (r := 1) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hlse.2 (constRight := true)
  exact h_0

private theorem rdef_dy_2_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    d_4.Holds unspecified (envAt env0 rd_11.depth tv kv) M0 .fp32 rd_11.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_11.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_11.reads (envAt env0 rd_11.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_11.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_11.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_11.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have h_0 : d_4.Holds unspecified (envAt env0 rd_11.depth tv kv) M0 .fp32 (t_316) := by
    have hlse := lse_0_holds hisa hparams hruns hdreads hagree ht1 (by have : (summary.ntid : ℤ) = 128 := rfl; omega) rfl
    exact rule_lseScale hisa ht1 (by omega) rfl hlse.1 (r := 2) (nat_lt_of_blt rfl) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) (keys_contains_of_fullMask (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (m := 0) (r := 2) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hlse.2 (constRight := true)
  exact h_0

private theorem rdef_dy_3_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ)) :
    d_4.Holds unspecified (envAt env0 rd_12.depth tv kv) M0 .fp32 rd_12.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_12.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_12.reads (envAt env0 rd_12.depth tv kv) M0 := hdreads.1 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) tv kv
  have hbm : IntBndsHold bm_2 (envAt env0 rd_12.depth tv kv) := IntBndsHold_envAt_tid hbm0 rd_12.depth tv kv (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) ht1 ht2
  have hfs : AffFactsHold fs_0 (envAt env0 rd_12.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs; have _ := ht1; have _ := ht2
  have h_0 : d_4.Holds unspecified (envAt env0 rd_12.depth tv kv) M0 .fp32 (t_317) := by
    have hlse := lse_0_holds hisa hparams hruns hdreads hagree ht1 (by have : (summary.ntid : ℤ) = 128 := rfl; omega) rfl
    exact rule_lseScale hisa ht1 (by omega) rfl hlse.1 (r := 3) (nat_lt_of_blt rfl) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of checks_ok))))))))) (keys_contains_of_fullMask (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of checks_ok)))))))) (m := 0) (r := 3) (nat_lt_of_blt rfl) (nat_lt_of_blt rfl)) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hlse.2 (constRight := true)
  exact h_0

private theorem rdef_dy_4_holds {unspecified : Unspecified ℝ} {env0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    (tv kv nTrips : ℤ) (ht1 : (0 : ℤ) ≤ tv) (ht2 : tv ≤ (127 : ℤ))
    (hk1 : (0 : ℤ) ≤ kv) (hk2 : kv < nTrips) (hkLe : kv ≤ (127 : ℤ))
    (hkEq : (t_373).evalVal env0 M0 = some (.int nTrips)) :
    d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 rd_0.body := by
  have hagree : EnvGlobalAgree env0 (envAt env0 rd_0.depth tv kv) := (EnvGlobalAgree.refl env0).envAt _ tv kv
  have hreads : summary.ReadsWithinList rd_0.reads (envAt env0 rd_0.depth tv kv) M0 := hdreads.1 _ (List.Mem.head _) tv kv
  have hbm : IntBndsHold bm_8 (envAt env0 rd_0.depth tv kv) := IntBndsHold_envAt hbm0 rd_0.depth tv kv ht1 ht2 hk1 hkLe
  have hfsBase : AffFactsHold fs_0 (envAt env0 rd_0.depth tv kv) M0 := AffFactsHold_of_agree hagree (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
  have hkEq' : (t_373).evalVal (envAt env0 rd_0.depth tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))]
  have hfs : AffFactsHold fs_1 (envAt env0 rd_0.depth tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm hfsBase 36 rd_0.depth (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq' hk2) hfsBase
  have _ := hisa; have _ := hparams; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hbm; have _ := hfs
  have h_0 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_96) := by
    refine rule_splitVar (mid := 63) hbm (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (fun hbm_9 => ?_) (fun hbm_10 => ?_)
    · have _ := hbm_9
      have h_0 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_96) := by
        refine rule_splitVar (mid := 31) hbm_9 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))) (fun hbm_11 => ?_) (fun hbm_12 => ?_)
        · have _ := hbm_11
          have h_0 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_79) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := (evalAffGo_sound hbm_11 hfs 36 (t_40) _ htv).1 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))); injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => rdef_dy_0_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
          have h_1 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_92) := rule_selp_deadElse_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_11 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_0
          have h_2 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_93) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_11 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) h_1
          have h_3 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_94) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_11 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_2
          have h_4 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_95) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_11 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) h_3
          have h_5 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_96) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_11 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_4
          exact h_5
        · have _ := hbm_12
          have h_0 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_82) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := (evalAffGo_sound hbm_12 hfs 36 (t_47) _ htv).1 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))); injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => rdef_dy_1_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
          have h_1 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_91) := rule_selp_deadElse_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_12 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_0
          have h_2 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_92) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_12 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_1
          have h_3 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_93) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_12 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) h_2
          have h_4 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_94) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_12 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_3
          have h_5 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_95) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_12 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_4
          have h_6 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_96) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_12 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) h_5
          exact h_6
      exact h_0
    · have _ := hbm_10
      have h_0 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_94) := by
        refine rule_splitVar (mid := 95) hbm_10 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))) (fun hbm_13 => ?_) (fun hbm_14 => ?_)
        · have _ := hbm_13
          have h_0 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_85) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := (evalAffGo_sound hbm_13 hfs 36 (t_54) _ htv).1 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))); injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => rdef_dy_2_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
          have h_1 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_90) := rule_selp_deadElse_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_13 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_0
          have h_2 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_91) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_13 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_1
          have h_3 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_92) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_13 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_2
          have h_4 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_93) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_13 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_3
          have h_5 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_94) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_13 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_4
          exact h_5
        · have _ := hbm_14
          have h_0 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_88) := rule_dy_readOf_bounded hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun _ => True) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := (evalAffGo_sound hbm_14 hfs 36 (t_61) _ htv).1 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))); injection hz with hz; subst hz; omega) (fun _ _ => trivial) (fun tv kv ht _ => rdef_dy_3_holds hisa hparams hruns hdreads (IntBndsHold_summaryBnds hparams (IntBndsHold_nil env0)) (AffFactsHold_nil env0 M0) tv kv ht.1 ht.2)
          have h_1 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_89) := rule_selp_deadElse_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) hbm_14 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_0
          have h_2 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_90) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_14 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_1
          have h_3 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_91) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_14 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_2
          have h_4 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_92) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_14 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_3
          have h_5 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_93) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_14 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_4
          have h_6 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_94) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) hbm_14 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_5
          exact h_6
      have h_1 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_95) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_10 hfs (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_0
      have h_2 : d_4.Holds unspecified (envAt env0 rd_0.depth tv kv) M0 .fp32 (t_96) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) hbm_10 hfs (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_1
      exact h_2
  exact h_0

private theorem fmafold_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_6.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 144) tArg (t_373)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 144) tArg (t_373)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_365, t_372)]) (fuel := 36) (tripsMax := 128) hruns hagree hbm0 hfs0 (List.Mem.head _) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_0.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.head _) tv 0
    have hbm_init : IntBndsHold bm_7 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_3.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (127 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_373) _ hkEq).1 (2) (128) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_0.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.head _) tv kv
    have hbm_p : IntBndsHold bm_8 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hgfs_e
    have hkEq_p : (t_373).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_4_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
      have h_2 : d_5.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_371) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_371) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_372) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem fmafold_1_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_6.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 145) tArg (t_373)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 145) tArg (t_373)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_365, t_375)]) (fuel := 36) (tripsMax := 128) hruns hagree hbm0 hfs0 (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_1.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.head _)) tv 0
    have hbm_init : IntBndsHold bm_7 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_3.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (127 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_373) _ hkEq).1 (2) (128) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_1.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.head _)) tv kv
    have hbm_p : IntBndsHold bm_8 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hgfs_e
    have hkEq_p : (t_373).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_4_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
      have h_2 : d_5.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_374) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_374) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_375) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem fmafold_2_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_6.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 142) tArg (t_373)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 142) tArg (t_373)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_365, t_379)]) (fuel := 36) (tripsMax := 128) hruns hagree hbm0 hfs0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_2.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv 0
    have hbm_init : IntBndsHold bm_7 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_3.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (127 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_373) _ hkEq).1 (2) (128) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_2.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) tv kv
    have hbm_p : IntBndsHold bm_8 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hgfs_e
    have hkEq_p : (t_373).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_4_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
      have h_2 : d_5.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_378) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _)) rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_378) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_379) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem fmafold_3_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (hparams : summary.ParamsWithin env0 M0)
    (hruns : summary.DefsRun unspecified env0 M0) (hdreads : summary.DefsReadsWithin env0 M0)
    (hagree : EnvGlobalAgree env0 env)
    (hbm0 : IntBndsHold bm_0 env0) (hfs0 : AffFactsHold fs_0 env0 M0)
    {tArg : SymTerm} (htNoR : tArg.noRounding = true)
    (htBnd : ∀ tv : ℤ, tArg.evalVal env M0 = some (.int tv) → (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) :
    d_6.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 143) tArg (t_373)) ∧
    m_3.Holds unspecified env M0 .fp32 (.app2 (.carried 540 3 143) tArg (t_373)) := by
  refine rule_fmaFold_fp32 (ftz := true) (pairs := [(t_365, t_381)]) (fuel := 36) (tripsMax := 128) hruns hagree hbm0 hfs0 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) rfl rfl rfl htNoR (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) htBnd (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))) (by decide) (by decide) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (fun tv ht1 ht2 => ?_) (fun tv kv nTrips ht1 ht2 hkLo hkLt hkEq p hp => ?_)
  · have hagree_i : EnvGlobalAgree env0 (envAt env0 0 tv 0) := (EnvGlobalAgree.refl env0).envAt 0 tv 0
    have hreads : summary.ReadsWithinList fold_3.reads (envAt env0 0 tv 0) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv 0
    have hbm_init : IntBndsHold bm_7 (envAt env0 0 tv 0) := IntBndsHold_envAt hbm0 0 tv 0 ht1 ht2 le_rfl le_rfl
    have hfs_init : AffFactsHold fs_0 (envAt env0 0 tv 0) M0 := AffFactsHold_of_agree hagree_i (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hfs0
    have _ := hisa; have _ := hreads; have _ := hbm_init; have _ := hfs_init
    have h_0 : d_3.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
    have hm_0 : m_0.Holds unspecified (envAt env0 0 tv 0) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_0
    exact hm_0
  · have hkLeMax : kv ≤ (127 : ℤ) := by obtain ⟨z, hz, _, hzHi⟩ := (evalAffGo_sound hbm0 hfs0 36 (t_373) _ hkEq).1 (2) (128) (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))); injection hz with hz; omega
    have hagree_p : EnvGlobalAgree env0 (envAt env0 0 tv kv) := (EnvGlobalAgree.refl env0).envAt 0 tv kv
    have hreads : summary.ReadsWithinList fold_3.reads (envAt env0 0 tv kv) M0 := hdreads.2.2 _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) tv kv
    have hbm_p : IntBndsHold bm_8 (envAt env0 0 tv kv) := IntBndsHold_envAt hbm0 0 tv kv ht1 ht2 hkLo hkLeMax
    have hgfs_e : AffFactsHold fs_0 env0 M0 := hfs0
    have hfs_p0 : AffFactsHold fs_0 (envAt env0 0 tv kv) M0 := AffFactsHold_of_agree hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) hgfs_e
    have hkEq_p : (t_373).evalVal (envAt env0 0 tv kv) M0 = some (.int nTrips) := by rwa [evalVal_eq_of_noLocalVars hagree_p (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))]
    have hfs_p : AffFactsHold fs_1 (envAt env0 0 tv kv) M0 := AffFactsHold_cons (affFact_tripLt hbm_p hfs_p0 36 0 (by simp only [envAt, reduceCtorEq, ↓reduceIte]) hkEq_p hkLt) hfs_p0
    have _ := hisa; have _ := hreads; have _ := hbm_p; have _ := hfs_p; have _ := hgfs_e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    ·
      have h_0 : d_4.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_dy_readOf_bounded hruns hagree_p (List.Mem.head _) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (Bool.and_eq_true _ _ |>.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) (Pt := fun tv => (0 : ℤ) ≤ tv ∧ tv ≤ (127 : ℤ)) (Pk := fun kv' => kv' = kv) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_p .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) _ htv; injection hz with hz; subst hz; omega) (fun kv' hkv' => by simp only [SymTerm.evalVal, envAt, reduceCtorEq, ↓reduceIte, Option.some.injEq, Val.int.injEq] at hkv'; exact hkv'.symm) (fun tv kv' ht hk => by rw [hk]; exact rdef_dy_4_holds hisa hparams hruns hdreads hbm0 hgfs_e tv kv nTrips ht.1 ht.2 hkLo hkLt hkLeMax hkEq)
      have h_1 : d_3.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_const (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok)))))))))
      have h_2 : d_5.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_380) := rule_leafRead (ρ := { lo := (-6 : ℚ), hi := 6, negInf := false }) hreads (List.Mem.head _) (List.Mem.head _) rfl rfl rfl (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))
      have hm_0 : m_1.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_365) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_0
      have hm_1 : m_0.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (SymTerm.const 0) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))) h_1
      have hm_2 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_380) := rule_magOfDyEst (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_2
      have hm_3 : m_2.Holds unspecified (envAt env0 0 tv kv) M0 .fp32 (t_381) := rule_magSelpExact rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hm_1 hm_2
      exact ⟨hm_0, hm_3, rfl⟩

private theorem write_0_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_0 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.inf .fp32 i_3).Holds unspecified env M0 w_0.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.inf .fp32 i_3).Holds unspecified env M0 (t_313) := by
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
    (WriteDyEst.inf .fp32 i_3).Holds unspecified env M0 w_1.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have hw_0 : (WriteDyEst.inf .fp32 i_3).Holds unspecified env M0 (t_313) := by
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
    (WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4))).Holds unspecified env M0 w_2.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_6.Holds unspecified env M0 .fp32 (t_386) := (fmafold_0_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_1 : d_6.Holds unspecified env M0 .fp32 (t_387) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_0
  have h_2 : d_6.Holds unspecified env M0 .fp32 (t_388) := (fmafold_1_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_3 : d_6.Holds unspecified env M0 .fp32 (t_389) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_2
  have hm_0 : m_3.Holds unspecified env M0 .fp32 (t_386) := (fmafold_0_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (t_387) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) hm_0
  have hm_2 : m_3.Holds unspecified env M0 .fp32 (t_388) := (fmafold_1_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_3 : m_3.Holds unspecified env M0 .fp32 (t_389) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) hm_2
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4))).Holds unspecified env M0 (t_390) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_1 h_3 hm_1 hm_3
  exact hw_0

private theorem write_3_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa)
    (hreads : summary.ReadsWithin w_3 env M0)
    (hparams : summary.ParamsWithin env M0)
    (htid : ThreadIn summary.ntid env)
    (hruns : summary.DefsRun unspecified env M0)
    (hdreads : summary.DefsReadsWithin env M0) :
    (WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4))).Holds unspecified env M0 w_3.ptxValue := by
  have hagree : EnvGlobalAgree env env := EnvGlobalAgree.refl env
  have _ := hisa; have _ := hreads; have _ := hparams; have _ := htid; have _ := hruns; have _ := hdreads; have _ := hagree
  have hbm_0 : IntBndsHold bm_0 env := IntBndsHold_summaryBnds hparams (IntBndsHold_nil env)
  have hbm_tid : IntBndsHold bm_1 env := IntBndsHold_tid hbm_0 htid
  have hfs_0 : AffFactsHold fs_0 env M0 := AffFactsHold_nil env M0
  have _ := hbm_0; have _ := hbm_tid; have _ := hfs_0
  have h_0 : d_6.Holds unspecified env M0 .fp32 (t_391) := (fmafold_2_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_1 : d_6.Holds unspecified env M0 .fp32 (t_392) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_0
  have h_2 : d_6.Holds unspecified env M0 .fp32 (t_393) := (fmafold_3_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).1
  have h_3 : d_6.Holds unspecified env M0 .fp32 (t_394) := rule_selp_deadThen_dy (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) h_2
  have hm_0 : m_3.Holds unspecified env M0 .fp32 (t_391) := (fmafold_2_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_1 : m_3.Holds unspecified env M0 .fp32 (t_392) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hm_0
  have hm_2 : m_3.Holds unspecified env M0 .fp32 (t_393) := (fmafold_3_holds hisa hparams hruns hdreads hagree hbm_0 hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (fun tv htv => by obtain ⟨z, hz, h1, h2⟩ := hbm_tid .tid 0 127 (beq_iff_eq.mp (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of checks_ok)))))))))) _ htv; injection hz with hz; subst hz; omega)).2
  have hm_3 : m_3.Holds unspecified env M0 .fp32 (t_394) := rule_selp_deadThen_mag (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) hbm_tid hfs_0 (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) hm_2
  have hw_0 : (WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4))).Holds unspecified env M0 (t_395) := rule_writePair_cvtPack rfl (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok))))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) (CheckTree.leaf_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))) h_1 h_3 hm_1 hm_3
  exact hw_0

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨[(WriteDyEst.inf .fp32 i_3)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.inf .fp32 i_3), List.Mem.head _, write_0_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.inf .fp32 i_3)], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of checks_ok))))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.inf .fp32 i_3), List.Mem.head _, write_1_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4))), List.Mem.head _, write_2_holds hisa hreads hparams htid hruns hdreads⟩⟩
  · exact ⟨[(WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4)))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of (CheckTree.left_of (CheckTree.right_of (CheckTree.left_of (CheckTree.left_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of (CheckTree.right_of checks_ok)))))))))), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨(WriteDyEst.pair FTy.bf16x2 (d_7, d_7) (some (m_4, m_4))), List.Mem.head _, write_3_holds hisa hreads hparams htid hruns hdreads⟩⟩

#print axioms write_fits

end FA_2.flash_fwd_splitkv_combine_kernel.f85840f010.Numerics
