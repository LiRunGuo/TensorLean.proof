import FA3.prepare_varlen_num_blocks_kernel.be785c1fa1.Internal.DRF.Summary
import Reconstruct.DlfDrf.ProofTrack
import Reconstruct.DlfDrf.TrackedDrf

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof instantiating
this kernel's concrete `summary` (`sync`, `sharedAccesses`, `globalWrites`) via
genuine `SyncModel.Before` proof-tracking (zero `Check`, zero SMT, zero `sorryAx`,
zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN5flash32prepare_varlen_num_blocks_kernelILi4ELb1EEEviiiPKiS2_S2_S2_S2_S2_iiiiiN7cutlass10FastDivmodES4_PiS5_S5_S5_S5_bbbi

namespace FA_3.prepare_varlen_num_blocks_kernel.be785c1fa1.DRF

private theorem sync_checked : summary.sync.checkUniformBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_uniformBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,0,1), (0,0,2), (0,0,3), (0,0,4), (0,0,5), (0,0,6), (0,0,7), (0,0,8), (0,0,9), (0,0,10), (0,0,11), (0,0,12), (0,0,13), (0,0,14), (0,0,15)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([(1,true)], [(0,true)]), ([(2,true)], [(0,true), (1,true)]), ([(3,true)], [(0,true), (1,false), (2,true)]), ([(4,true)], [(0,true), (1,false), (3,true)]), ([(4,true)], [(0,true), (1,false), (3,true)]), ([(4,true)], [(0,true), (1,false), (3,true)]), ([(4,true)], [(0,true), (1,false), (3,true)]), ([(5,true)], [(0,true), (1,false), (2,true), (3,true), (4,true)]), ([(6,true)], [(0,true), (1,false), (3,true), (5,true)]), ([(6,true)], [(0,true), (1,false), (3,true), (5,true)]), ([(6,true)], [(0,true), (1,false), (3,true), (5,true)]), ([(6,true)], [(0,true), (1,false), (3,true), (5,true)]), ([(7,true)], [(0,true), (1,false), (2,true), (3,true), (4,true), (5,true), (6,true)]), ([(8,true)], [(0,true), (1,false), (3,true), (5,true), (7,true)]), ([(8,true)], [(0,true), (1,false), (3,true), (5,true), (7,true)]), ([(8,true)], [(0,true), (1,false), (3,true), (5,true), (7,true)]), ([(8,true)], [(0,true), (1,false), (3,true), (5,true), (7,true)]), ([(9,true)], [(0,true), (1,false), (2,true), (3,true), (4,true), (5,true), (6,true), (7,true), (8,true)]), ([(10,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true)]), ([(10,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true)]), ([(10,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true)]), ([(10,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true)]), ([(11,true)], [(0,true), (1,false), (2,true), (3,true), (4,true), (5,true), (6,true), (7,true), (8,true), (9,true), (10,true)]), ([(12,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true)]), ([(12,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true)]), ([(12,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true)]), ([(12,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true)]), ([(13,true)], [(0,true), (1,false), (2,true), (3,true), (4,true), (5,true), (6,true), (7,true), (8,true), (9,true), (10,true), (11,true), (12,true)]), ([(14,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true)]), ([(14,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true)]), ([(14,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true)]), ([(14,true)], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true)]), ([(15,true)], [(0,true), (1,false), (2,true), (3,true), (4,true), (5,true), (6,true), (7,true), (8,true), (9,true), (10,true), (11,true), (12,true), (13,true), (14,true)]), ([], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true), (15,true)]), ([], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true), (15,true)]), ([], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true), (15,true)]), ([], [(0,true), (1,false), (3,true), (5,true), (7,true), (9,true), (11,true), (13,true), (15,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  none, none, none, none,
  none, none, none, none,
  none, none, none, none,
  none, none, none, none,
  none, none, none, none,
  none, none, none, none,
  none, none, none, none,
  none, none, none, none,
  none, none, none, none,
  none, none
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,0)
    ],
  [
      (0,0), (1,16), (2,32), (3,48), (4,64), (5,80), (6,96), (7,112), (8,128), (9,144), (10,160), (11,176), (12,192), (13,208), (14,224), (15,240),
      (16,256), (17,272), (18,288), (19,304), (20,320), (21,336), (22,352), (23,368), (24,384), (25,400), (26,416), (27,432), (28,448), (29,464), (30,480), (31,496),
      (32,512), (33,528), (34,544), (35,560), (36,576), (37,592), (38,608), (39,624), (40,640), (41,656), (42,672), (43,688), (44,704), (45,720), (46,736), (47,752),
      (48,768), (49,784), (50,800), (51,816), (52,832), (53,848), (54,864), (55,880), (56,896), (57,912), (58,928), (59,944), (60,960), (61,976), (62,992), (63,1008),
      (64,1024), (65,1040), (66,1056), (67,1072), (68,1088), (69,1104), (70,1120), (71,1136), (72,1152), (73,1168), (74,1184), (75,1200), (76,1216), (77,1232), (78,1248), (79,1264),
      (80,1280), (81,1296), (82,1312), (83,1328), (84,1344), (85,1360), (86,1376), (87,1392), (88,1408), (89,1424), (90,1440), (91,1456), (92,1472), (93,1488), (94,1504), (95,1520),
      (96,1536), (97,1552), (98,1568), (99,1584), (100,1600), (101,1616), (102,1632), (103,1648), (104,1664), (105,1680), (106,1696), (107,1712), (108,1728), (109,1744), (110,1760), (111,1776),
      (112,1792), (113,1808), (114,1824), (115,1840), (116,1856), (117,1872), (118,1888), (119,1904), (120,1920), (121,1936), (122,1952), (123,1968), (124,1984), (125,2000), (126,2016), (127,2032)
    ]
]
private def pureRepsTable : List (Nat × Nat) := [(0,0), (3,1)]
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), none, none, some (16,1), none, none, none, none, some (16,1), none, none, none, none, some (16,1), none, none, none, none, some (16,1), none, none, none, none, some (16,1), none, none, none, none, some (16,1), none, none, none, none, some (16,1), none, none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := []
private def modTable : List (List (Nat × Nat)) := List.replicate 38 []
private def disjTable : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ) := [
  (0, true, 0, 4, 0, 4, 0),
  (0, true, 1, 16, 1, 16, 0)
]

private def pairRuleRows : List (List TrackedPairRule) := [
  [.pureTidSelf, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.benignSameAddr, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.readOnly, .topBar0 true 2, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3, .topBar0 true 3],
  [.readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 4, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5, .topBar0 true 5],
  [.readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 6, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7, .topBar0 true 7],
  [.readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 8, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9, .topBar0 true 9],
  [.readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 10, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11, .topBar0 true 11],
  [.readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 12, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .topBar0 true 13, .topBar0 true 13, .topBar0 true 13, .topBar0 true 13, .topBar0 true 13, .topBar0 true 13, .topBar0 true 13, .topBar0 true 13, .topBar0 true 13],
  [.readOnly, .readOnly, .readOnly, .readOnly, .topBar0 true 14, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly, .topBar0 true 14, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .topBar0 true 14, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .topBar0 true 14, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .topBar0 true 15, .topBar0 true 15, .topBar0 true 15, .topBar0 true 15],
  [.readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly],
  [.readOnly]
]

private theorem tables_bar_checked : checkPrecompBarTable summary barIdxsTable barPairsTable barAccsTable = true := by decide
private theorem tables_iv_checked : checkPrecompIntervals summary ivTable = true := by decide
private theorem tables_pure_checked : checkPrecompPureAddrs summary addrPool pureRepsTable pureTable = true := by decide
private theorem tables_mod_checked : checkPrecompModAddrs summary addrPool modRepsTable modTable = true := by decide
private theorem tables_disj_checked : checkPrecompDisj addrPool disjTable = true := by decide
private theorem shared_rules_checked : summary.checkTrackedPairRows barPairsTable barAccsTable ivTable addrPool pureTable modTable disjTable pairRuleRows = true := by decide

/-- Intra-CTA shared-memory Data-Race-Freedom proved directly via `SyncModel.Before`
(real synchronization happens-before from `cta_sync_deadlock_free`) and general disjointness. -/
theorem shared_drf :
    summary.TrackedSharedDRF (memSpec (𝕜 := ℝ)) params binding :=
  summary.trackedSharedDRF_of_rows cta_sync_deadlock_free
    tables_bar_checked tables_iv_checked tables_pure_checked tables_mod_checked tables_disj_checked shared_rules_checked

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjoint layout.outputs = true := by
  intro sz layout hlay
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.prepare_varlen_num_blocks_kernel_spec] at sz hlay ⊢
  repeat split at hlay
  all_goals
    injection hlay with hlay_eq; subst hlay_eq
    repeat split
    all_goals rfl

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) (fun _ _ _ => True) := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler.prepare_varlen_num_blocks_kernel_spec]
    repeat split
    all_goals exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_distinctBuffers hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom (`TrackedDRF`) theorem. -/
theorem drf_holds :
    summary.TrackedDRF (memSpec (𝕜 := ℝ)) params binding :=
  summary.trackedDRFUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end FA_3.prepare_varlen_num_blocks_kernel.be785c1fa1.DRF
