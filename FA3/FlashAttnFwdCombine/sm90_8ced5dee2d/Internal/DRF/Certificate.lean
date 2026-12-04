import FA3.FlashAttnFwdCombine.sm90_8ced5dee2d.Internal.DRF.Summary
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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi8EEENS5_ILi128EEEEEELi6ELi256ELi1ELb0ELb1ENS_6half_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE

namespace FA_3.FlashAttnFwdCombine.«8ced5dee2d».DRF

private theorem sync_checked : summary.sync.checkBarSyncCpAsync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_barSyncCpAsync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [4, 12, 28], some [0, 8, 24]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,1,0), (0,0,1), (0,1,1), (0,0,2), (1,0,1), (0,1,2), (1,0,2), (1,1,1), (1,1,2)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([(0,true)], []), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  some (18464, 18464), some (18472, 18472), some (18464, 18464), some (0, 1020),
  some (0, 1020), some (1024, 2044), some (1024, 2044), some (2080, 6160),
  some (6176, 10256), some (10272, 14352), some (1024, 2044), some (0, 1020),
  some (0, 1020), some (1024, 2044), some (2048, 2076), some (2048, 2076),
  some (0, 2044), some (14368, 18448), some (2080, 6160), some (0, 2044),
  some (2080, 6160), some (6176, 10256), some (0, 2044), some (6176, 10256),
  some (10272, 14352), some (0, 2044), some (10272, 14352), some (14368, 18448),
  some (0, 2044), some (2080, 18448), some (2080, 14352), some (18464, 18464),
  some (0, 1020), some (0, 1020), some (1024, 2044), some (1024, 2044),
  some (2080, 6160), some (6176, 10256), some (10272, 14352), some (1024, 2044),
  some (0, 1020), some (0, 1020), some (1024, 2044), some (2048, 2076),
  some (2048, 2076), some (0, 2044), some (14368, 18448), some (2080, 6160),
  some (0, 2044), some (2080, 6160), some (6176, 10256), some (0, 2044),
  some (6176, 10256), some (10272, 14352), some (0, 2044), some (10272, 14352),
  some (14368, 18448), some (0, 2044), some (2080, 18448), some (2080, 14352)
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,18464)
    ],
  [
      (0,18472)
    ],
  [
      (0,0), (1,4), (2,8), (3,12), (4,16), (5,20), (6,24), (7,28), (8,32), (9,36), (10,40), (11,44), (12,48), (13,52), (14,56), (15,60),
      (16,64), (17,68), (18,72), (19,76), (20,80), (21,84), (22,88), (23,92), (24,96), (25,100), (26,104), (27,108), (28,112), (29,116), (30,120), (31,124)
    ],
  [
      (0,1056), (1,1060), (2,1064), (3,1068), (4,1072), (5,1076), (6,1080), (7,1084), (8,1024), (9,1028), (10,1032), (11,1036), (12,1040), (13,1044), (14,1048), (15,1052),
      (16,1120), (17,1124), (18,1128), (19,1132), (20,1136), (21,1140), (22,1144), (23,1148), (24,1088), (25,1092), (26,1096), (27,1100), (28,1104), (29,1108), (30,1112), (31,1116)
    ],
  [
      (0,0), (1,16), (2,32), (3,48), (4,64), (5,80), (6,96), (7,112), (8,128), (9,144), (10,160), (11,176), (12,192), (13,208), (14,224), (15,240),
      (16,256), (17,272), (18,288), (19,304), (20,320), (21,336), (22,352), (23,368), (24,384), (25,400), (26,416), (27,432), (28,448), (29,464), (30,480), (31,496)
    ],
  [
      (0,1056), (1,1024), (2,1120), (3,1088), (4,1188), (5,1156), (6,1252), (7,1220), (8,1320), (9,1288), (10,1384), (11,1352), (12,1452), (13,1420), (14,1516), (15,1484),
      (16,1584), (17,1552), (18,1648), (19,1616), (20,1716), (21,1684), (22,1780), (23,1748), (24,1848), (25,1816), (26,1912), (27,1880), (28,1980), (29,1948), (30,2044), (31,2012)
    ],
  [
      (0,0), (1,32), (2,64), (3,96), (4,132), (5,164), (6,196), (7,228), (8,264), (9,296), (10,328), (11,360), (12,396), (13,428), (14,460), (15,492),
      (16,528), (17,560), (18,592), (19,624), (20,660), (21,692), (22,724), (23,756), (24,792), (25,824), (26,856), (27,888), (28,924), (29,956), (30,988), (31,1020)
    ],
  [
      (0,0)
    ],
  [
      (32,132), (33,128), (34,140), (35,136), (36,148), (37,144), (38,156), (39,152), (40,164), (41,160), (42,172), (43,168), (44,180), (45,176), (46,188), (47,184),
      (48,196), (49,192), (50,204), (51,200), (52,212), (53,208), (54,220), (55,216), (56,228), (57,224), (58,236), (59,232), (60,244), (61,240), (62,252), (63,248),
      (64,264), (65,268), (66,256), (67,260), (68,280), (69,284), (70,272), (71,276), (72,296), (73,300), (74,288), (75,292), (76,312), (77,316), (78,304), (79,308),
      (80,328), (81,332), (82,320), (83,324), (84,344), (85,348), (86,336), (87,340), (88,360), (89,364), (90,352), (91,356), (92,376), (93,380), (94,368), (95,372),
      (96,396), (97,392), (98,388), (99,384), (100,412), (101,408), (102,404), (103,400), (104,428), (105,424), (106,420), (107,416), (108,444), (109,440), (110,436), (111,432),
      (112,460), (113,456), (114,452), (115,448), (116,476), (117,472), (118,468), (119,464), (120,492), (121,488), (122,484), (123,480), (124,508), (125,504), (126,500), (127,496),
      (128,528), (129,532), (130,536), (131,540), (132,512), (133,516), (134,520), (135,524), (136,560), (137,564), (138,568), (139,572), (140,544), (141,548), (142,552), (143,556),
      (144,592), (145,596), (146,600), (147,604), (148,576), (149,580), (150,584), (151,588), (152,624), (153,628), (154,632), (155,636), (156,608), (157,612), (158,616), (159,620),
      (160,660), (161,656), (162,668), (163,664), (164,644), (165,640), (166,652), (167,648), (168,692), (169,688), (170,700), (171,696), (172,676), (173,672), (174,684), (175,680),
      (176,724), (177,720), (178,732), (179,728), (180,708), (181,704), (182,716), (183,712), (184,756), (185,752), (186,764), (187,760), (188,740), (189,736), (190,748), (191,744),
      (192,792), (193,796), (194,784), (195,788), (196,776), (197,780), (198,768), (199,772), (200,824), (201,828), (202,816), (203,820), (204,808), (205,812), (206,800), (207,804),
      (208,856), (209,860), (210,848), (211,852), (212,840), (213,844), (214,832), (215,836), (216,888), (217,892), (218,880), (219,884), (220,872), (221,876), (222,864), (223,868),
      (224,924), (225,920), (226,916), (227,912), (228,908), (229,904), (230,900), (231,896), (232,956), (233,952), (234,948), (235,944), (236,940), (237,936), (238,932), (239,928),
      (240,988), (241,984), (242,980), (243,976), (244,972), (245,968), (246,964), (247,960), (248,1020), (249,1016), (250,1012), (251,1008), (252,1004), (253,1000), (254,996), (255,992)
    ],
  [
      (32,1188), (33,1184), (34,1196), (35,1192), (36,1204), (37,1200), (38,1212), (39,1208), (40,1156), (41,1152), (42,1164), (43,1160), (44,1172), (45,1168), (46,1180), (47,1176),
      (48,1252), (49,1248), (50,1260), (51,1256), (52,1268), (53,1264), (54,1276), (55,1272), (56,1220), (57,1216), (58,1228), (59,1224), (60,1236), (61,1232), (62,1244), (63,1240),
      (64,1320), (65,1324), (66,1312), (67,1316), (68,1336), (69,1340), (70,1328), (71,1332), (72,1288), (73,1292), (74,1280), (75,1284), (76,1304), (77,1308), (78,1296), (79,1300),
      (80,1384), (81,1388), (82,1376), (83,1380), (84,1400), (85,1404), (86,1392), (87,1396), (88,1352), (89,1356), (90,1344), (91,1348), (92,1368), (93,1372), (94,1360), (95,1364),
      (96,1452), (97,1448), (98,1444), (99,1440), (100,1468), (101,1464), (102,1460), (103,1456), (104,1420), (105,1416), (106,1412), (107,1408), (108,1436), (109,1432), (110,1428), (111,1424),
      (112,1516), (113,1512), (114,1508), (115,1504), (116,1532), (117,1528), (118,1524), (119,1520), (120,1484), (121,1480), (122,1476), (123,1472), (124,1500), (125,1496), (126,1492), (127,1488),
      (128,1584), (129,1588), (130,1592), (131,1596), (132,1568), (133,1572), (134,1576), (135,1580), (136,1552), (137,1556), (138,1560), (139,1564), (140,1536), (141,1540), (142,1544), (143,1548),
      (144,1648), (145,1652), (146,1656), (147,1660), (148,1632), (149,1636), (150,1640), (151,1644), (152,1616), (153,1620), (154,1624), (155,1628), (156,1600), (157,1604), (158,1608), (159,1612),
      (160,1716), (161,1712), (162,1724), (163,1720), (164,1700), (165,1696), (166,1708), (167,1704), (168,1684), (169,1680), (170,1692), (171,1688), (172,1668), (173,1664), (174,1676), (175,1672),
      (176,1780), (177,1776), (178,1788), (179,1784), (180,1764), (181,1760), (182,1772), (183,1768), (184,1748), (185,1744), (186,1756), (187,1752), (188,1732), (189,1728), (190,1740), (191,1736),
      (192,1848), (193,1852), (194,1840), (195,1844), (196,1832), (197,1836), (198,1824), (199,1828), (200,1816), (201,1820), (202,1808), (203,1812), (204,1800), (205,1804), (206,1792), (207,1796),
      (208,1912), (209,1916), (210,1904), (211,1908), (212,1896), (213,1900), (214,1888), (215,1892), (216,1880), (217,1884), (218,1872), (219,1876), (220,1864), (221,1868), (222,1856), (223,1860),
      (224,1980), (225,1976), (226,1972), (227,1968), (228,1964), (229,1960), (230,1956), (231,1952), (232,1948), (233,1944), (234,1940), (235,1936), (236,1932), (237,1928), (238,1924), (239,1920),
      (240,2044), (241,2040), (242,2036), (243,2032), (244,2028), (245,2024), (246,2020), (247,2016), (248,2012), (249,2008), (250,2004), (251,2000), (252,1996), (253,1992), (254,1988), (255,1984)
    ],
  [
      (32,512), (33,528), (34,544), (35,560), (36,576), (37,592), (38,608), (39,624), (40,640), (41,656), (42,672), (43,688), (44,704), (45,720), (46,736), (47,752),
      (48,768), (49,784), (50,800), (51,816), (52,832), (53,848), (54,864), (55,880), (56,896), (57,912), (58,928), (59,944), (60,960), (61,976), (62,992), (63,1008),
      (64,1024), (65,1040), (66,1056), (67,1072), (68,1088), (69,1104), (70,1120), (71,1136), (72,1152), (73,1168), (74,1184), (75,1200), (76,1216), (77,1232), (78,1248), (79,1264),
      (80,1280), (81,1296), (82,1312), (83,1328), (84,1344), (85,1360), (86,1376), (87,1392), (88,1408), (89,1424), (90,1440), (91,1456), (92,1472), (93,1488), (94,1504), (95,1520),
      (96,1536), (97,1552), (98,1568), (99,1584), (100,1600), (101,1616), (102,1632), (103,1648), (104,1664), (105,1680), (106,1696), (107,1712), (108,1728), (109,1744), (110,1760), (111,1776),
      (112,1792), (113,1808), (114,1824), (115,1840), (116,1856), (117,1872), (118,1888), (119,1904), (120,1920), (121,1936), (122,1952), (123,1968), (124,1984), (125,2000), (126,2016), (127,2032),
      (128,2048), (129,2064), (130,2080), (131,2096), (132,2112), (133,2128), (134,2144), (135,2160), (136,2176), (137,2192), (138,2208), (139,2224), (140,2240), (141,2256), (142,2272), (143,2288),
      (144,2304), (145,2320), (146,2336), (147,2352), (148,2368), (149,2384), (150,2400), (151,2416), (152,2432), (153,2448), (154,2464), (155,2480), (156,2496), (157,2512), (158,2528), (159,2544),
      (160,2560), (161,2576), (162,2592), (163,2608), (164,2624), (165,2640), (166,2656), (167,2672), (168,2688), (169,2704), (170,2720), (171,2736), (172,2752), (173,2768), (174,2784), (175,2800),
      (176,2816), (177,2832), (178,2848), (179,2864), (180,2880), (181,2896), (182,2912), (183,2928), (184,2944), (185,2960), (186,2976), (187,2992), (188,3008), (189,3024), (190,3040), (191,3056),
      (192,3072), (193,3088), (194,3104), (195,3120), (196,3136), (197,3152), (198,3168), (199,3184), (200,3200), (201,3216), (202,3232), (203,3248), (204,3264), (205,3280), (206,3296), (207,3312),
      (208,3328), (209,3344), (210,3360), (211,3376), (212,3392), (213,3408), (214,3424), (215,3440), (216,3456), (217,3472), (218,3488), (219,3504), (220,3520), (221,3536), (222,3552), (223,3568),
      (224,3584), (225,3600), (226,3616), (227,3632), (228,3648), (229,3664), (230,3680), (231,3696), (232,3712), (233,3728), (234,3744), (235,3760), (236,3776), (237,3792), (238,3808), (239,3824),
      (240,3840), (241,3856), (242,3872), (243,3888), (244,3904), (245,3920), (246,3936), (247,3952), (248,3968), (249,3984), (250,4000), (251,4016), (252,4032), (253,4048), (254,4064), (255,4080)
    ],
  [
      (32,1060), (33,1028), (34,1124), (35,1092), (36,1184), (37,1152), (38,1248), (39,1216), (40,1324), (41,1292), (42,1388), (43,1356), (44,1448), (45,1416), (46,1512), (47,1480),
      (48,1588), (49,1556), (50,1652), (51,1620), (52,1712), (53,1680), (54,1776), (55,1744), (56,1852), (57,1820), (58,1916), (59,1884), (60,1976), (61,1944), (62,2040), (63,2008),
      (64,1064), (65,1032), (66,1128), (67,1096), (68,1196), (69,1164), (70,1260), (71,1228), (72,1312), (73,1280), (74,1376), (75,1344), (76,1444), (77,1412), (78,1508), (79,1476),
      (80,1592), (81,1560), (82,1656), (83,1624), (84,1724), (85,1692), (86,1788), (87,1756), (88,1840), (89,1808), (90,1904), (91,1872), (92,1972), (93,1940), (94,2036), (95,2004),
      (96,1068), (97,1036), (98,1132), (99,1100), (100,1192), (101,1160), (102,1256), (103,1224), (104,1316), (105,1284), (106,1380), (107,1348), (108,1440), (109,1408), (110,1504), (111,1472),
      (112,1596), (113,1564), (114,1660), (115,1628), (116,1720), (117,1688), (118,1784), (119,1752), (120,1844), (121,1812), (122,1908), (123,1876), (124,1968), (125,1936), (126,2032), (127,2000),
      (128,1072), (129,1040), (130,1136), (131,1104), (132,1204), (133,1172), (134,1268), (135,1236), (136,1336), (137,1304), (138,1400), (139,1368), (140,1468), (141,1436), (142,1532), (143,1500),
      (144,1568), (145,1536), (146,1632), (147,1600), (148,1700), (149,1668), (150,1764), (151,1732), (152,1832), (153,1800), (154,1896), (155,1864), (156,1964), (157,1932), (158,2028), (159,1996),
      (160,1076), (161,1044), (162,1140), (163,1108), (164,1200), (165,1168), (166,1264), (167,1232), (168,1340), (169,1308), (170,1404), (171,1372), (172,1464), (173,1432), (174,1528), (175,1496),
      (176,1572), (177,1540), (178,1636), (179,1604), (180,1696), (181,1664), (182,1760), (183,1728), (184,1836), (185,1804), (186,1900), (187,1868), (188,1960), (189,1928), (190,2024), (191,1992),
      (192,1080), (193,1048), (194,1144), (195,1112), (196,1212), (197,1180), (198,1276), (199,1244), (200,1328), (201,1296), (202,1392), (203,1360), (204,1460), (205,1428), (206,1524), (207,1492),
      (208,1576), (209,1544), (210,1640), (211,1608), (212,1708), (213,1676), (214,1772), (215,1740), (216,1824), (217,1792), (218,1888), (219,1856), (220,1956), (221,1924), (222,2020), (223,1988),
      (224,1084), (225,1052), (226,1148), (227,1116), (228,1208), (229,1176), (230,1272), (231,1240), (232,1332), (233,1300), (234,1396), (235,1364), (236,1456), (237,1424), (238,1520), (239,1488),
      (240,1580), (241,1548), (242,1644), (243,1612), (244,1704), (245,1672), (246,1768), (247,1736), (248,1828), (249,1796), (250,1892), (251,1860), (252,1952), (253,1920), (254,2016), (255,1984)
    ],
  [
      (32,4), (33,36), (34,68), (35,100), (36,128), (37,160), (38,192), (39,224), (40,268), (41,300), (42,332), (43,364), (44,392), (45,424), (46,456), (47,488),
      (48,532), (49,564), (50,596), (51,628), (52,656), (53,688), (54,720), (55,752), (56,796), (57,828), (58,860), (59,892), (60,920), (61,952), (62,984), (63,1016),
      (64,8), (65,40), (66,72), (67,104), (68,140), (69,172), (70,204), (71,236), (72,256), (73,288), (74,320), (75,352), (76,388), (77,420), (78,452), (79,484),
      (80,536), (81,568), (82,600), (83,632), (84,668), (85,700), (86,732), (87,764), (88,784), (89,816), (90,848), (91,880), (92,916), (93,948), (94,980), (95,1012),
      (96,12), (97,44), (98,76), (99,108), (100,136), (101,168), (102,200), (103,232), (104,260), (105,292), (106,324), (107,356), (108,384), (109,416), (110,448), (111,480),
      (112,540), (113,572), (114,604), (115,636), (116,664), (117,696), (118,728), (119,760), (120,788), (121,820), (122,852), (123,884), (124,912), (125,944), (126,976), (127,1008),
      (128,16), (129,48), (130,80), (131,112), (132,148), (133,180), (134,212), (135,244), (136,280), (137,312), (138,344), (139,376), (140,412), (141,444), (142,476), (143,508),
      (144,512), (145,544), (146,576), (147,608), (148,644), (149,676), (150,708), (151,740), (152,776), (153,808), (154,840), (155,872), (156,908), (157,940), (158,972), (159,1004),
      (160,20), (161,52), (162,84), (163,116), (164,144), (165,176), (166,208), (167,240), (168,284), (169,316), (170,348), (171,380), (172,408), (173,440), (174,472), (175,504),
      (176,516), (177,548), (178,580), (179,612), (180,640), (181,672), (182,704), (183,736), (184,780), (185,812), (186,844), (187,876), (188,904), (189,936), (190,968), (191,1000),
      (192,24), (193,56), (194,88), (195,120), (196,156), (197,188), (198,220), (199,252), (200,272), (201,304), (202,336), (203,368), (204,404), (205,436), (206,468), (207,500),
      (208,520), (209,552), (210,584), (211,616), (212,652), (213,684), (214,716), (215,748), (216,768), (217,800), (218,832), (219,864), (220,900), (221,932), (222,964), (223,996),
      (224,28), (225,60), (226,92), (227,124), (228,152), (229,184), (230,216), (231,248), (232,276), (233,308), (234,340), (235,372), (236,400), (237,432), (238,464), (239,496),
      (240,524), (241,556), (242,588), (243,620), (244,648), (245,680), (246,712), (247,744), (248,772), (249,804), (250,836), (251,868), (252,896), (253,928), (254,960), (255,992)
    ],
  [
      (32,4), (64,8), (96,12), (128,16), (160,20), (192,24), (224,28)
    ],
  [
      (0,2080), (1,2096), (2,2112), (3,2128), (4,2144), (5,2160), (6,2176), (7,2192), (8,2208), (9,2224), (10,2240), (11,2256), (12,2272), (13,2288), (14,2304), (15,2320),
      (16,2336), (17,2352), (18,2368), (19,2384), (20,2400), (21,2416), (22,2432), (23,2448), (24,2464), (25,2480), (26,2496), (27,2512), (28,2528), (29,2544), (30,2560), (31,2576)
    ],
  [
      (32,2592), (33,2608), (34,2624), (35,2640), (36,2656), (37,2672), (38,2688), (39,2704), (40,2720), (41,2736), (42,2752), (43,2768), (44,2784), (45,2800), (46,2816), (47,2832),
      (48,2848), (49,2864), (50,2880), (51,2896), (52,2912), (53,2928), (54,2944), (55,2960), (56,2976), (57,2992), (58,3008), (59,3024), (60,3040), (61,3056), (62,3072), (63,3088),
      (64,3104), (65,3120), (66,3136), (67,3152), (68,3168), (69,3184), (70,3200), (71,3216), (72,3232), (73,3248), (74,3264), (75,3280), (76,3296), (77,3312), (78,3328), (79,3344),
      (80,3360), (81,3376), (82,3392), (83,3408), (84,3424), (85,3440), (86,3456), (87,3472), (88,3488), (89,3504), (90,3520), (91,3536), (92,3552), (93,3568), (94,3584), (95,3600),
      (96,3616), (97,3632), (98,3648), (99,3664), (100,3680), (101,3696), (102,3712), (103,3728), (104,3744), (105,3760), (106,3776), (107,3792), (108,3808), (109,3824), (110,3840), (111,3856),
      (112,3872), (113,3888), (114,3904), (115,3920), (116,3936), (117,3952), (118,3968), (119,3984), (120,4000), (121,4016), (122,4032), (123,4048), (124,4064), (125,4080), (126,0), (127,16),
      (128,32), (129,48), (130,64), (131,80), (132,96), (133,112), (134,128), (135,144), (136,160), (137,176), (138,192), (139,208), (140,224), (141,240), (142,256), (143,272),
      (144,288), (145,304), (146,320), (147,336), (148,352), (149,368), (150,384), (151,400), (152,416), (153,432), (154,448), (155,464), (156,480), (157,496), (158,512), (159,528),
      (160,544), (161,560), (162,576), (163,592), (164,608), (165,624), (166,640), (167,656), (168,672), (169,688), (170,704), (171,720), (172,736), (173,752), (174,768), (175,784),
      (176,800), (177,816), (178,832), (179,848), (180,864), (181,880), (182,896), (183,912), (184,928), (185,944), (186,960), (187,976), (188,992), (189,1008), (190,1024), (191,1040),
      (192,1056), (193,1072), (194,1088), (195,1104), (196,1120), (197,1136), (198,1152), (199,1168), (200,1184), (201,1200), (202,1216), (203,1232), (204,1248), (205,1264), (206,1280), (207,1296),
      (208,1312), (209,1328), (210,1344), (211,1360), (212,1376), (213,1392), (214,1408), (215,1424), (216,1440), (217,1456), (218,1472), (219,1488), (220,1504), (221,1520), (222,1536), (223,1552),
      (224,1568), (225,1584), (226,1600), (227,1616), (228,1632), (229,1648), (230,1664), (231,1680), (232,1696), (233,1712), (234,1728), (235,1744), (236,1760), (237,1776), (238,1792), (239,1808),
      (240,1824), (241,1840), (242,1856), (243,1872), (244,1888), (245,1904), (246,1920), (247,1936), (248,1952), (249,1968), (250,1984), (251,2000), (252,2016), (253,2032), (254,2048), (255,2064)
    ]
]
private def pureRepsTable : List (Nat × Nat) := [(0,0), (1,1), (3,2), (5,3), (7,4), (10,5), (11,6), (14,7), (32,8), (34,9), (36,10), (39,11), (40,12), (43,13)]
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), some (0,1), none, some (0,2), some (0,2), some (0,3), some (0,3), some (2080,4), some (6176,4), some (10272,4), some (0,5), some (0,6), some (0,6), some (0,5), some (2048,7), none, none, some (14368,4), some (2080,4), none, some (2080,4), some (6176,4), none, some (6176,4), some (10272,4), none, some (10272,4), some (14368,4), none, none, none, none, some (0,8), some (0,8), some (0,9), some (0,9), some (2080,10), some (6176,10), some (10272,10), some (0,11), some (0,12), some (0,12), some (0,11), some (2048,13), none, none, some (14368,10), some (2080,10), none, some (2080,10), some (6176,10), none, some (6176,10), some (10272,10), none, some (10272,10), some (14368,10), none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := [(4096,2080,7,14), (4096,2080,29,14), (4096,2080,30,14), (4096,2080,36,15), (4096,2080,58,15), (4096,2080,59,15)]
private def modTable : List (List (Nat × Nat)) := [[], [], [], [], [], [], [], [(4096,14)], [(4096,14)], [(4096,14)], [], [], [], [], [], [], [], [(4096,14)], [(4096,14)], [], [(4096,14)], [(4096,14)], [], [(4096,14)], [(4096,14)], [], [(4096,14)], [(4096,14)], [], [(4096,14)], [(4096,14)], [], [], [], [], [], [(4096,15)], [(4096,15)], [(4096,15)], [], [], [], [], [], [], [], [(4096,15)], [(4096,15)], [], [(4096,15)], [(4096,15)], [], [(4096,15)], [(4096,15)], [], [(4096,15)], [(4096,15)], [], [(4096,15)], [(4096,15)]]
private def disjTable : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ) := [
  (0, true, 0, 8, 0, 8, 0),
  (0, true, 1, 4, 1, 4, 0),
  (0, true, 2, 4, 2, 4, 0),
  (0, false, 2, 4, 8, 4, 0),
  (0, true, 3, 4, 3, 4, 0),
  (0, false, 3, 4, 9, 4, 0),
  (0, true, 4, 16, 4, 16, 0),
  (4096, true, 14, 16, 14, 16, 0),
  (0, false, 4, 16, 10, 16, 0),
  (4096, true, 14, 16, 15, 16, 0),
  (0, true, 5, 4, 5, 4, 0),
  (0, false, 5, 4, 11, 4, 0),
  (0, true, 6, 4, 6, 4, 0),
  (0, false, 6, 4, 12, 4, 0),
  (0, true, 7, 4, 7, 4, 0),
  (0, false, 7, 4, 13, 4, 0),
  (0, true, 8, 4, 8, 4, 0),
  (0, true, 9, 4, 9, 4, 0),
  (0, true, 10, 16, 10, 16, 0),
  (4096, true, 15, 16, 15, 16, 0),
  (0, true, 11, 4, 11, 4, 0),
  (0, true, 12, 4, 12, 4, 0),
  (0, true, 13, 4, 13, 4, 0)
]

private def pairRuleRows : List (List TrackedPairRule) := [
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.splitTid (.pureTid) (.progOrder), .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.readOnly, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly],
  [.splitTid (.pureTid) (.progOrder), .splitTid (.pureTid) (.guardContra), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .splitTid (.pureTid) (.guardContra), .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .intervalDisj, .splitTid (.pureTid) (.progOrder), .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .pureTidAll, .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly],
  [.readOnly, .splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .pureTidAll, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.splitTid (.pureTid) (.progOrder), .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpSameLoop true 0 4), .intervalDisj, .splitTid (.pureTidMod 4096) (.cpLoopSelfToAfter true), .intervalDisj, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .pureTidAll, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 0 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 0 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .pureTidAll, .intervalDisj, .intervalDisj, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .pureTidAll, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 1 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 1 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .pureTidAll, .intervalDisj, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .pureTidAll, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 2 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 2 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .pureTidAll, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTidMod 4096) (.cpSameLoop true 3 4), .splitTid (.pureTidMod 4096) (.cpSameLoop true 3 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .readOnly, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly],
  [.splitTid (.pureTid) (.progOrder), .splitTid (.pureTid) (.guardContra), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .splitTid (.pureTid) (.guardContra), .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4)],
  [.readOnly, .readOnly, .intervalDisj, .splitTid (.pureTid) (.progOrder), .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly],
  [.readOnly, .splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.splitTid (.pureTid) (.progOrder), .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpSameLoop true 0 4), .intervalDisj, .splitTid (.pureTidMod 4096) (.cpLoopSelfToAfter true), .intervalDisj],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 0 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 0 4)],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 1 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 1 4)],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 2 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 2 4)],
  [.readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly],
  [.readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTidMod 4096) (.cpSameLoop true 3 4), .splitTid (.pureTidMod 4096) (.cpSameLoop true 3 4)],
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
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel.FlashAttnFwdCombine_spec] at sz hlay ⊢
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
    dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel.FlashAttnFwdCombine_spec]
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

end FA_3.FlashAttnFwdCombine.«8ced5dee2d».DRF
