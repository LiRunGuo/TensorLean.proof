import FA2.flash_fwd_splitkv_combine_kernel.sm100_be367b91fd.Internal.DRF.Summary
import Reconstruct.DlfDrf.ProofTrack
import Reconstruct.DlfDrf.TrackedDrf

/-! Standalone, `ProofCore`-only Data-Race-Freedom & DRF-SC proof instantiating
this kernel's concrete `summary` (`sync`, `sharedAccesses`, `globalWrites`) via
genuine `SyncModel.Before` proof-tracking (zero `Check`, zero SMT, zero `sorryAx`,
zero `native_decide`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 2000000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.DlfDrf
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi7ELb1EEEvNS_16Flash_fwd_paramsE

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_be367b91fd.DRF

private theorem sync_checked : summary.sync.checkUniformBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_uniformBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [0, 11]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,0,1)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([], [(0,true)]), ([], [(0,true)]), ([], [(0,true)]), ([], [(0,true)]), ([(1,true)], [(0,true)]), ([(1,true)], [(0,true)]), ([(1,true)], [(0,true)]), ([(1,true)], [(0,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  some (0, 632), some (640, 1272), some (1280, 1912), some (1920, 2552),
  some (0, 632), some (640, 1272), some (1280, 1912), some (1920, 2552),
  some (0, 632), some (640, 1272), some (1280, 1912), some (1920, 2552),
  none, none, none, none,
  none
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,0), (1,4), (2,8), (3,12), (4,20), (5,24), (6,28), (7,32), (8,40), (9,44), (10,48), (11,52), (12,60), (13,64), (14,68), (15,72),
      (16,80), (17,84), (18,88), (19,92), (20,100), (21,104), (22,108), (23,112), (24,120), (25,124), (26,128), (27,132), (28,140), (29,144), (30,148), (31,152),
      (32,160), (33,164), (34,168), (35,172), (36,180), (37,184), (38,188), (39,192), (40,200), (41,204), (42,208), (43,212), (44,220), (45,224), (46,228), (47,232),
      (48,240), (49,244), (50,248), (51,252), (52,260), (53,264), (54,268), (55,272), (56,280), (57,284), (58,288), (59,292), (60,300), (61,304), (62,308), (63,312),
      (64,320), (65,324), (66,328), (67,332), (68,340), (69,344), (70,348), (71,352), (72,360), (73,364), (74,368), (75,372), (76,380), (77,384), (78,388), (79,392),
      (80,400), (81,404), (82,408), (83,412), (84,420), (85,424), (86,428), (87,432), (88,440), (89,444), (90,448), (91,452), (92,460), (93,464), (94,468), (95,472),
      (96,480), (97,484), (98,488), (99,492), (100,500), (101,504), (102,508), (103,512), (104,520), (105,524), (106,528), (107,532), (108,540), (109,544), (110,548), (111,552),
      (112,560), (113,564), (114,568), (115,572), (116,580), (117,584), (118,588), (119,592), (120,600), (121,604), (122,608), (123,612), (124,620), (125,624), (126,628), (127,632)
    ],
  [
      (0,640), (1,644), (2,648), (3,652), (4,660), (5,664), (6,668), (7,672), (8,680), (9,684), (10,688), (11,692), (12,700), (13,704), (14,708), (15,712),
      (16,720), (17,724), (18,728), (19,732), (20,740), (21,744), (22,748), (23,752), (24,760), (25,764), (26,768), (27,772), (28,780), (29,784), (30,788), (31,792),
      (32,800), (33,804), (34,808), (35,812), (36,820), (37,824), (38,828), (39,832), (40,840), (41,844), (42,848), (43,852), (44,860), (45,864), (46,868), (47,872),
      (48,880), (49,884), (50,888), (51,892), (52,900), (53,904), (54,908), (55,912), (56,920), (57,924), (58,928), (59,932), (60,940), (61,944), (62,948), (63,952),
      (64,960), (65,964), (66,968), (67,972), (68,980), (69,984), (70,988), (71,992), (72,1000), (73,1004), (74,1008), (75,1012), (76,1020), (77,1024), (78,1028), (79,1032),
      (80,1040), (81,1044), (82,1048), (83,1052), (84,1060), (85,1064), (86,1068), (87,1072), (88,1080), (89,1084), (90,1088), (91,1092), (92,1100), (93,1104), (94,1108), (95,1112),
      (96,1120), (97,1124), (98,1128), (99,1132), (100,1140), (101,1144), (102,1148), (103,1152), (104,1160), (105,1164), (106,1168), (107,1172), (108,1180), (109,1184), (110,1188), (111,1192),
      (112,1200), (113,1204), (114,1208), (115,1212), (116,1220), (117,1224), (118,1228), (119,1232), (120,1240), (121,1244), (122,1248), (123,1252), (124,1260), (125,1264), (126,1268), (127,1272)
    ],
  [
      (0,1280), (1,1284), (2,1288), (3,1292), (4,1300), (5,1304), (6,1308), (7,1312), (8,1320), (9,1324), (10,1328), (11,1332), (12,1340), (13,1344), (14,1348), (15,1352),
      (16,1360), (17,1364), (18,1368), (19,1372), (20,1380), (21,1384), (22,1388), (23,1392), (24,1400), (25,1404), (26,1408), (27,1412), (28,1420), (29,1424), (30,1428), (31,1432),
      (32,1440), (33,1444), (34,1448), (35,1452), (36,1460), (37,1464), (38,1468), (39,1472), (40,1480), (41,1484), (42,1488), (43,1492), (44,1500), (45,1504), (46,1508), (47,1512),
      (48,1520), (49,1524), (50,1528), (51,1532), (52,1540), (53,1544), (54,1548), (55,1552), (56,1560), (57,1564), (58,1568), (59,1572), (60,1580), (61,1584), (62,1588), (63,1592),
      (64,1600), (65,1604), (66,1608), (67,1612), (68,1620), (69,1624), (70,1628), (71,1632), (72,1640), (73,1644), (74,1648), (75,1652), (76,1660), (77,1664), (78,1668), (79,1672),
      (80,1680), (81,1684), (82,1688), (83,1692), (84,1700), (85,1704), (86,1708), (87,1712), (88,1720), (89,1724), (90,1728), (91,1732), (92,1740), (93,1744), (94,1748), (95,1752),
      (96,1760), (97,1764), (98,1768), (99,1772), (100,1780), (101,1784), (102,1788), (103,1792), (104,1800), (105,1804), (106,1808), (107,1812), (108,1820), (109,1824), (110,1828), (111,1832),
      (112,1840), (113,1844), (114,1848), (115,1852), (116,1860), (117,1864), (118,1868), (119,1872), (120,1880), (121,1884), (122,1888), (123,1892), (124,1900), (125,1904), (126,1908), (127,1912)
    ],
  [
      (0,1920), (1,1924), (2,1928), (3,1932), (4,1940), (5,1944), (6,1948), (7,1952), (8,1960), (9,1964), (10,1968), (11,1972), (12,1980), (13,1984), (14,1988), (15,1992),
      (16,2000), (17,2004), (18,2008), (19,2012), (20,2020), (21,2024), (22,2028), (23,2032), (24,2040), (25,2044), (26,2048), (27,2052), (28,2060), (29,2064), (30,2068), (31,2072),
      (32,2080), (33,2084), (34,2088), (35,2092), (36,2100), (37,2104), (38,2108), (39,2112), (40,2120), (41,2124), (42,2128), (43,2132), (44,2140), (45,2144), (46,2148), (47,2152),
      (48,2160), (49,2164), (50,2168), (51,2172), (52,2180), (53,2184), (54,2188), (55,2192), (56,2200), (57,2204), (58,2208), (59,2212), (60,2220), (61,2224), (62,2228), (63,2232),
      (64,2240), (65,2244), (66,2248), (67,2252), (68,2260), (69,2264), (70,2268), (71,2272), (72,2280), (73,2284), (74,2288), (75,2292), (76,2300), (77,2304), (78,2308), (79,2312),
      (80,2320), (81,2324), (82,2328), (83,2332), (84,2340), (85,2344), (86,2348), (87,2352), (88,2360), (89,2364), (90,2368), (91,2372), (92,2380), (93,2384), (94,2388), (95,2392),
      (96,2400), (97,2404), (98,2408), (99,2412), (100,2420), (101,2424), (102,2428), (103,2432), (104,2440), (105,2444), (106,2448), (107,2452), (108,2460), (109,2464), (110,2468), (111,2472),
      (112,2480), (113,2484), (114,2488), (115,2492), (116,2500), (117,2504), (118,2508), (119,2512), (120,2520), (121,2524), (122,2528), (123,2532), (124,2540), (125,2544), (126,2548), (127,2552)
    ],
  [
      (0,0), (1,20), (2,40), (3,60), (4,80), (5,100), (6,120), (7,140), (8,160), (9,180), (10,200), (11,220), (12,240), (13,260), (14,280), (15,300),
      (16,320), (17,340), (18,360), (19,380), (20,400), (21,420), (22,440), (23,460), (24,480), (25,500), (26,520), (27,540), (28,560), (29,580), (30,600), (31,620),
      (32,4), (33,24), (34,44), (35,64), (36,84), (37,104), (38,124), (39,144), (40,164), (41,184), (42,204), (43,224), (44,244), (45,264), (46,284), (47,304),
      (48,324), (49,344), (50,364), (51,384), (52,404), (53,424), (54,444), (55,464), (56,484), (57,504), (58,524), (59,544), (60,564), (61,584), (62,604), (63,624),
      (64,8), (65,28), (66,48), (67,68), (68,88), (69,108), (70,128), (71,148), (72,168), (73,188), (74,208), (75,228), (76,248), (77,268), (78,288), (79,308),
      (80,328), (81,348), (82,368), (83,388), (84,408), (85,428), (86,448), (87,468), (88,488), (89,508), (90,528), (91,548), (92,568), (93,588), (94,608), (95,628),
      (96,12), (97,32), (98,52), (99,72), (100,92), (101,112), (102,132), (103,152), (104,172), (105,192), (106,212), (107,232), (108,252), (109,272), (110,292), (111,312),
      (112,332), (113,352), (114,372), (115,392), (116,412), (117,432), (118,452), (119,472), (120,492), (121,512), (122,532), (123,552), (124,572), (125,592), (126,612), (127,632)
    ],
  [
      (0,640), (1,660), (2,680), (3,700), (4,720), (5,740), (6,760), (7,780), (8,800), (9,820), (10,840), (11,860), (12,880), (13,900), (14,920), (15,940),
      (16,960), (17,980), (18,1000), (19,1020), (20,1040), (21,1060), (22,1080), (23,1100), (24,1120), (25,1140), (26,1160), (27,1180), (28,1200), (29,1220), (30,1240), (31,1260),
      (32,644), (33,664), (34,684), (35,704), (36,724), (37,744), (38,764), (39,784), (40,804), (41,824), (42,844), (43,864), (44,884), (45,904), (46,924), (47,944),
      (48,964), (49,984), (50,1004), (51,1024), (52,1044), (53,1064), (54,1084), (55,1104), (56,1124), (57,1144), (58,1164), (59,1184), (60,1204), (61,1224), (62,1244), (63,1264),
      (64,648), (65,668), (66,688), (67,708), (68,728), (69,748), (70,768), (71,788), (72,808), (73,828), (74,848), (75,868), (76,888), (77,908), (78,928), (79,948),
      (80,968), (81,988), (82,1008), (83,1028), (84,1048), (85,1068), (86,1088), (87,1108), (88,1128), (89,1148), (90,1168), (91,1188), (92,1208), (93,1228), (94,1248), (95,1268),
      (96,652), (97,672), (98,692), (99,712), (100,732), (101,752), (102,772), (103,792), (104,812), (105,832), (106,852), (107,872), (108,892), (109,912), (110,932), (111,952),
      (112,972), (113,992), (114,1012), (115,1032), (116,1052), (117,1072), (118,1092), (119,1112), (120,1132), (121,1152), (122,1172), (123,1192), (124,1212), (125,1232), (126,1252), (127,1272)
    ],
  [
      (0,1280), (1,1300), (2,1320), (3,1340), (4,1360), (5,1380), (6,1400), (7,1420), (8,1440), (9,1460), (10,1480), (11,1500), (12,1520), (13,1540), (14,1560), (15,1580),
      (16,1600), (17,1620), (18,1640), (19,1660), (20,1680), (21,1700), (22,1720), (23,1740), (24,1760), (25,1780), (26,1800), (27,1820), (28,1840), (29,1860), (30,1880), (31,1900),
      (32,1284), (33,1304), (34,1324), (35,1344), (36,1364), (37,1384), (38,1404), (39,1424), (40,1444), (41,1464), (42,1484), (43,1504), (44,1524), (45,1544), (46,1564), (47,1584),
      (48,1604), (49,1624), (50,1644), (51,1664), (52,1684), (53,1704), (54,1724), (55,1744), (56,1764), (57,1784), (58,1804), (59,1824), (60,1844), (61,1864), (62,1884), (63,1904),
      (64,1288), (65,1308), (66,1328), (67,1348), (68,1368), (69,1388), (70,1408), (71,1428), (72,1448), (73,1468), (74,1488), (75,1508), (76,1528), (77,1548), (78,1568), (79,1588),
      (80,1608), (81,1628), (82,1648), (83,1668), (84,1688), (85,1708), (86,1728), (87,1748), (88,1768), (89,1788), (90,1808), (91,1828), (92,1848), (93,1868), (94,1888), (95,1908),
      (96,1292), (97,1312), (98,1332), (99,1352), (100,1372), (101,1392), (102,1412), (103,1432), (104,1452), (105,1472), (106,1492), (107,1512), (108,1532), (109,1552), (110,1572), (111,1592),
      (112,1612), (113,1632), (114,1652), (115,1672), (116,1692), (117,1712), (118,1732), (119,1752), (120,1772), (121,1792), (122,1812), (123,1832), (124,1852), (125,1872), (126,1892), (127,1912)
    ],
  [
      (0,1920), (1,1940), (2,1960), (3,1980), (4,2000), (5,2020), (6,2040), (7,2060), (8,2080), (9,2100), (10,2120), (11,2140), (12,2160), (13,2180), (14,2200), (15,2220),
      (16,2240), (17,2260), (18,2280), (19,2300), (20,2320), (21,2340), (22,2360), (23,2380), (24,2400), (25,2420), (26,2440), (27,2460), (28,2480), (29,2500), (30,2520), (31,2540),
      (32,1924), (33,1944), (34,1964), (35,1984), (36,2004), (37,2024), (38,2044), (39,2064), (40,2084), (41,2104), (42,2124), (43,2144), (44,2164), (45,2184), (46,2204), (47,2224),
      (48,2244), (49,2264), (50,2284), (51,2304), (52,2324), (53,2344), (54,2364), (55,2384), (56,2404), (57,2424), (58,2444), (59,2464), (60,2484), (61,2504), (62,2524), (63,2544),
      (64,1928), (65,1948), (66,1968), (67,1988), (68,2008), (69,2028), (70,2048), (71,2068), (72,2088), (73,2108), (74,2128), (75,2148), (76,2168), (77,2188), (78,2208), (79,2228),
      (80,2248), (81,2268), (82,2288), (83,2308), (84,2328), (85,2348), (86,2368), (87,2388), (88,2408), (89,2428), (90,2448), (91,2468), (92,2488), (93,2508), (94,2528), (95,2548),
      (96,1932), (97,1952), (98,1972), (99,1992), (100,2012), (101,2032), (102,2052), (103,2072), (104,2092), (105,2112), (106,2132), (107,2152), (108,2172), (109,2192), (110,2212), (111,2232),
      (112,2252), (113,2272), (114,2292), (115,2312), (116,2332), (117,2352), (118,2372), (119,2392), (120,2412), (121,2432), (122,2452), (123,2472), (124,2492), (125,2512), (126,2532), (127,2552)
    ]
]
private def pureRepsTable : List (Nat × Nat) := [(0,0), (1,1), (2,2), (3,3), (4,4), (5,5), (6,6), (7,7), (8,4), (9,5), (10,6), (11,7)]
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), some (0,1), some (0,2), some (0,3), some (0,4), some (0,5), some (0,6), some (0,7), some (0,4), some (0,5), some (0,6), some (0,7), none, none, none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := []
private def modTable : List (List (Nat × Nat)) := List.replicate 17 []
private def disjTable : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ) := [
  (0, true, 0, 4, 0, 4, 0),
  (0, true, 1, 4, 1, 4, 0),
  (0, true, 2, 4, 2, 4, 0),
  (0, true, 3, 4, 3, 4, 0),
  (0, true, 4, 4, 4, 4, 0),
  (0, true, 5, 4, 5, 4, 0),
  (0, true, 6, 4, 6, 4, 0),
  (0, true, 7, 4, 7, 4, 0)
]

private def pairRuleRows : List (List TrackedPairRule) := [
  [.pureTidSelf, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.readOnly, .readOnly, .readOnly, .readOnly, .splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly, .intervalDisj, .splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .readOnly, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.progOrder), .intervalDisj, .readOnly, .readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.progOrder), .readOnly, .readOnly, .readOnly, .readOnly, .readOnly],
  [.pureTidSelf, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.pureTidSelf, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.pureTidSelf, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.pureTidSelf, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.readOnly, .readOnly, .readOnly, .readOnly, .readOnly],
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

private theorem written_views_eq : (summary.globalWrites.map (·.elem.view)).eraseDups = [1, 0] := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjointWithInputs (memSpec (𝕜 := 𝕜)).stateViews.outputs [1, 0] layout.inputs layout.outputs = true := by
  intro sz layout hlay
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template.flash_fwd_splitkv_combine_kernel_spec] at sz hlay ⊢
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
    dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_fwd_launch_template.flash_fwd_splitkv_combine_kernel_spec]
    repeat split
    all_goals exact ⟨_, rfl⟩
  have hbuf : ∀ sz layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjointWithInputs (memSpec (𝕜 := ℝ)).stateViews.outputs
        (summary.globalWrites.map (·.elem.view)).eraseDups layout.inputs layout.outputs = true := by
    rw [written_views_eq]
    exact hbuf_poly (𝕜 := ℝ)
  exact summary.globalOneWriter_of_uniformSpanBytes_writtenBuffers hlayout hbuf global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom (`TrackedDRF`) theorem. -/
theorem drf_holds :
    summary.TrackedDRF (memSpec (𝕜 := ℝ)) params binding :=
  summary.trackedDRFUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_be367b91fd.DRF
