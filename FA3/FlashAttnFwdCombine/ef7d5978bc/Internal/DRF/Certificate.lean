import FA3.FlashAttnFwdCombine.ef7d5978bc.Internal.DRF.Summary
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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi5ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE

namespace FA_3.FlashAttnFwdCombine.ef7d5978bc.DRF

private theorem sync_checked : summary.sync.checkBarSyncCpAsync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_barSyncCpAsync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [4, 12, 25], some [0, 8, 21]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,1,0), (0,0,1), (0,1,1), (0,0,2), (1,0,1), (0,1,2), (1,0,2), (1,1,1), (1,1,2)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([(0,true)], []), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  some (18496, 18496), some (18504, 18504), some (18496, 18496), some (0, 1020),
  some (0, 1020), some (1024, 2044), some (1024, 2044), some (2112, 6192),
  some (6208, 10288), some (10304, 14384), some (1024, 2044), some (0, 1020),
  some (0, 1020), some (1024, 2044), some (2048, 2108), some (2048, 2108),
  some (0, 2044), some (14400, 18480), some (2112, 6192), some (0, 2044),
  some (2112, 6192), some (6208, 10288), some (0, 2044), some (6208, 10288),
  some (10304, 14384), some (0, 2044), some (10304, 14384), some (14400, 18480),
  some (0, 2044), some (2112, 18480), some (2112, 14384), some (18496, 18496),
  some (0, 1020), some (0, 1020), some (1024, 2044), some (1024, 2044),
  some (2112, 6192), some (6208, 10288), some (10304, 14384), some (1024, 2044),
  some (0, 1020), some (0, 1020), some (1024, 2044), some (2048, 2108),
  some (2048, 2108), some (0, 2044), some (14400, 18480), some (2112, 6192),
  some (0, 2044), some (2112, 6192), some (6208, 10288), some (0, 2044),
  some (6208, 10288), some (10304, 14384), some (0, 2044), some (10304, 14384),
  some (14400, 18480), some (0, 2044), some (2112, 18480), some (2112, 14384)
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,18496)
    ],
  [
      (0,18504)
    ],
  [
      (0,0), (1,4), (2,8), (3,12), (4,16), (5,20), (6,24), (7,28), (8,32), (9,36), (10,40), (11,44), (12,48), (13,52), (14,56), (15,60),
      (16,68), (17,64), (18,76), (19,72), (20,84), (21,80), (22,92), (23,88), (24,100), (25,96), (26,108), (27,104), (28,116), (29,112), (30,124), (31,120)
    ],
  [
      (0,0), (1,16), (2,32), (3,48), (4,64), (5,80), (6,96), (7,112), (8,128), (9,144), (10,160), (11,176), (12,192), (13,208), (14,224), (15,240),
      (16,256), (17,272), (18,288), (19,304), (20,320), (21,336), (22,352), (23,368), (24,384), (25,400), (26,416), (27,432), (28,448), (29,464), (30,480), (31,496)
    ],
  [
      (0,0), (1,68), (2,136), (3,204), (4,272), (5,340), (6,408), (7,476), (8,544), (9,612), (10,680), (11,748), (12,816), (13,884), (14,952), (15,1020),
      (16,4), (17,64), (18,140), (19,200), (20,276), (21,336), (22,412), (23,472), (24,548), (25,608), (26,684), (27,744), (28,820), (29,880), (30,956), (31,1016)
    ],
  [
      (0,0), (16,4)
    ],
  [
      (32,136), (33,140), (34,128), (35,132), (36,152), (37,156), (38,144), (39,148), (40,168), (41,172), (42,160), (43,164), (44,184), (45,188), (46,176), (47,180),
      (48,204), (49,200), (50,196), (51,192), (52,220), (53,216), (54,212), (55,208), (56,236), (57,232), (58,228), (59,224), (60,252), (61,248), (62,244), (63,240),
      (64,272), (65,276), (66,280), (67,284), (68,256), (69,260), (70,264), (71,268), (72,304), (73,308), (74,312), (75,316), (76,288), (77,292), (78,296), (79,300),
      (80,340), (81,336), (82,348), (83,344), (84,324), (85,320), (86,332), (87,328), (88,372), (89,368), (90,380), (91,376), (92,356), (93,352), (94,364), (95,360),
      (96,408), (97,412), (98,400), (99,404), (100,392), (101,396), (102,384), (103,388), (104,440), (105,444), (106,432), (107,436), (108,424), (109,428), (110,416), (111,420),
      (112,476), (113,472), (114,468), (115,464), (116,460), (117,456), (118,452), (119,448), (120,508), (121,504), (122,500), (123,496), (124,492), (125,488), (126,484), (127,480),
      (128,544), (129,548), (130,552), (131,556), (132,560), (133,564), (134,568), (135,572), (136,512), (137,516), (138,520), (139,524), (140,528), (141,532), (142,536), (143,540),
      (144,612), (145,608), (146,620), (147,616), (148,628), (149,624), (150,636), (151,632), (152,580), (153,576), (154,588), (155,584), (156,596), (157,592), (158,604), (159,600),
      (160,680), (161,684), (162,672), (163,676), (164,696), (165,700), (166,688), (167,692), (168,648), (169,652), (170,640), (171,644), (172,664), (173,668), (174,656), (175,660),
      (176,748), (177,744), (178,740), (179,736), (180,764), (181,760), (182,756), (183,752), (184,716), (185,712), (186,708), (187,704), (188,732), (189,728), (190,724), (191,720),
      (192,816), (193,820), (194,824), (195,828), (196,800), (197,804), (198,808), (199,812), (200,784), (201,788), (202,792), (203,796), (204,768), (205,772), (206,776), (207,780),
      (208,884), (209,880), (210,892), (211,888), (212,868), (213,864), (214,876), (215,872), (216,852), (217,848), (218,860), (219,856), (220,836), (221,832), (222,844), (223,840),
      (224,952), (225,956), (226,944), (227,948), (228,936), (229,940), (230,928), (231,932), (232,920), (233,924), (234,912), (235,916), (236,904), (237,908), (238,896), (239,900),
      (240,1020), (241,1016), (242,1012), (243,1008), (244,1004), (245,1000), (246,996), (247,992), (248,988), (249,984), (250,980), (251,976), (252,972), (253,968), (254,964), (255,960)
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
      (32,8), (33,76), (34,128), (35,196), (36,280), (37,348), (38,400), (39,468), (40,552), (41,620), (42,672), (43,740), (44,824), (45,892), (46,944), (47,1012),
      (48,12), (49,72), (50,132), (51,192), (52,284), (53,344), (54,404), (55,464), (56,556), (57,616), (58,676), (59,736), (60,828), (61,888), (62,948), (63,1008),
      (64,16), (65,84), (66,152), (67,220), (68,256), (69,324), (70,392), (71,460), (72,560), (73,628), (74,696), (75,764), (76,800), (77,868), (78,936), (79,1004),
      (80,20), (81,80), (82,156), (83,216), (84,260), (85,320), (86,396), (87,456), (88,564), (89,624), (90,700), (91,760), (92,804), (93,864), (94,940), (95,1000),
      (96,24), (97,92), (98,144), (99,212), (100,264), (101,332), (102,384), (103,452), (104,568), (105,636), (106,688), (107,756), (108,808), (109,876), (110,928), (111,996),
      (112,28), (113,88), (114,148), (115,208), (116,268), (117,328), (118,388), (119,448), (120,572), (121,632), (122,692), (123,752), (124,812), (125,872), (126,932), (127,992),
      (128,32), (129,100), (130,168), (131,236), (132,304), (133,372), (134,440), (135,508), (136,512), (137,580), (138,648), (139,716), (140,784), (141,852), (142,920), (143,988),
      (144,36), (145,96), (146,172), (147,232), (148,308), (149,368), (150,444), (151,504), (152,516), (153,576), (154,652), (155,712), (156,788), (157,848), (158,924), (159,984),
      (160,40), (161,108), (162,160), (163,228), (164,312), (165,380), (166,432), (167,500), (168,520), (169,588), (170,640), (171,708), (172,792), (173,860), (174,912), (175,980),
      (176,44), (177,104), (178,164), (179,224), (180,316), (181,376), (182,436), (183,496), (184,524), (185,584), (186,644), (187,704), (188,796), (189,856), (190,916), (191,976),
      (192,48), (193,116), (194,184), (195,252), (196,288), (197,356), (198,424), (199,492), (200,528), (201,596), (202,664), (203,732), (204,768), (205,836), (206,904), (207,972),
      (208,52), (209,112), (210,188), (211,248), (212,292), (213,352), (214,428), (215,488), (216,532), (217,592), (218,668), (219,728), (220,772), (221,832), (222,908), (223,968),
      (224,56), (225,124), (226,176), (227,244), (228,296), (229,364), (230,416), (231,484), (232,536), (233,604), (234,656), (235,724), (236,776), (237,844), (238,896), (239,964),
      (240,60), (241,120), (242,180), (243,240), (244,300), (245,360), (246,420), (247,480), (248,540), (249,600), (250,660), (251,720), (252,780), (253,840), (254,900), (255,960)
    ],
  [
      (32,8), (48,12), (64,16), (80,20), (96,24), (112,28), (128,32), (144,36), (160,40), (176,44), (192,48), (208,52), (224,56), (240,60)
    ],
  [
      (0,2112), (1,2128), (2,2144), (3,2160), (4,2176), (5,2192), (6,2208), (7,2224), (8,2240), (9,2256), (10,2272), (11,2288), (12,2304), (13,2320), (14,2336), (15,2352),
      (16,2368), (17,2384), (18,2400), (19,2416), (20,2432), (21,2448), (22,2464), (23,2480), (24,2496), (25,2512), (26,2528), (27,2544), (28,2560), (29,2576), (30,2592), (31,2608)
    ],
  [
      (32,2624), (33,2640), (34,2656), (35,2672), (36,2688), (37,2704), (38,2720), (39,2736), (40,2752), (41,2768), (42,2784), (43,2800), (44,2816), (45,2832), (46,2848), (47,2864),
      (48,2880), (49,2896), (50,2912), (51,2928), (52,2944), (53,2960), (54,2976), (55,2992), (56,3008), (57,3024), (58,3040), (59,3056), (60,3072), (61,3088), (62,3104), (63,3120),
      (64,3136), (65,3152), (66,3168), (67,3184), (68,3200), (69,3216), (70,3232), (71,3248), (72,3264), (73,3280), (74,3296), (75,3312), (76,3328), (77,3344), (78,3360), (79,3376),
      (80,3392), (81,3408), (82,3424), (83,3440), (84,3456), (85,3472), (86,3488), (87,3504), (88,3520), (89,3536), (90,3552), (91,3568), (92,3584), (93,3600), (94,3616), (95,3632),
      (96,3648), (97,3664), (98,3680), (99,3696), (100,3712), (101,3728), (102,3744), (103,3760), (104,3776), (105,3792), (106,3808), (107,3824), (108,3840), (109,3856), (110,3872), (111,3888),
      (112,3904), (113,3920), (114,3936), (115,3952), (116,3968), (117,3984), (118,4000), (119,4016), (120,4032), (121,4048), (122,4064), (123,4080), (124,0), (125,16), (126,32), (127,48),
      (128,64), (129,80), (130,96), (131,112), (132,128), (133,144), (134,160), (135,176), (136,192), (137,208), (138,224), (139,240), (140,256), (141,272), (142,288), (143,304),
      (144,320), (145,336), (146,352), (147,368), (148,384), (149,400), (150,416), (151,432), (152,448), (153,464), (154,480), (155,496), (156,512), (157,528), (158,544), (159,560),
      (160,576), (161,592), (162,608), (163,624), (164,640), (165,656), (166,672), (167,688), (168,704), (169,720), (170,736), (171,752), (172,768), (173,784), (174,800), (175,816),
      (176,832), (177,848), (178,864), (179,880), (180,896), (181,912), (182,928), (183,944), (184,960), (185,976), (186,992), (187,1008), (188,1024), (189,1040), (190,1056), (191,1072),
      (192,1088), (193,1104), (194,1120), (195,1136), (196,1152), (197,1168), (198,1184), (199,1200), (200,1216), (201,1232), (202,1248), (203,1264), (204,1280), (205,1296), (206,1312), (207,1328),
      (208,1344), (209,1360), (210,1376), (211,1392), (212,1408), (213,1424), (214,1440), (215,1456), (216,1472), (217,1488), (218,1504), (219,1520), (220,1536), (221,1552), (222,1568), (223,1584),
      (224,1600), (225,1616), (226,1632), (227,1648), (228,1664), (229,1680), (230,1696), (231,1712), (232,1728), (233,1744), (234,1760), (235,1776), (236,1792), (237,1808), (238,1824), (239,1840),
      (240,1856), (241,1872), (242,1888), (243,1904), (244,1920), (245,1936), (246,1952), (247,1968), (248,1984), (249,2000), (250,2016), (251,2032), (252,2048), (253,2064), (254,2080), (255,2096)
    ]
]
private def pureRepsTable : List (Nat × Nat) := [(0,0), (1,1), (3,2), (7,3), (10,4), (14,5), (32,6), (36,7), (39,8), (43,9)]
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), some (0,1), none, some (0,2), some (0,2), some (1024,2), some (1024,2), some (2112,3), some (6208,3), some (10304,3), some (1024,4), some (0,4), some (0,4), some (1024,4), some (2048,5), none, none, some (14400,3), some (2112,3), none, some (2112,3), some (6208,3), none, some (6208,3), some (10304,3), none, some (10304,3), some (14400,3), none, none, none, none, some (0,6), some (0,6), some (1024,6), some (1024,6), some (2112,7), some (6208,7), some (10304,7), some (1024,8), some (0,8), some (0,8), some (1024,8), some (2048,9), none, none, some (14400,7), some (2112,7), none, some (2112,7), some (6208,7), none, some (6208,7), some (10304,7), none, some (10304,7), some (14400,7), none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := [(4096,2112,7,10), (4096,2112,29,10), (4096,2112,30,10), (4096,2112,36,11), (4096,2112,58,11), (4096,2112,59,11)]
private def modTable : List (List (Nat × Nat)) := [[], [], [], [], [], [], [], [(4096,10)], [(4096,10)], [(4096,10)], [], [], [], [], [], [], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [], [], [], [], [(4096,11)], [(4096,11)], [(4096,11)], [], [], [], [], [], [], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)]]
private def disjTable : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ) := [
  (0, true, 0, 8, 0, 8, 0),
  (0, true, 1, 4, 1, 4, 0),
  (0, true, 2, 4, 2, 4, 0),
  (0, false, 2, 4, 6, 4, 0),
  (0, true, 3, 16, 3, 16, 0),
  (4096, true, 10, 16, 10, 16, 0),
  (0, false, 3, 16, 7, 16, 0),
  (4096, true, 10, 16, 11, 16, 0),
  (0, true, 4, 4, 4, 4, 0),
  (0, false, 4, 4, 8, 4, 0),
  (0, true, 5, 4, 5, 4, 0),
  (0, false, 5, 4, 9, 4, 0),
  (0, true, 6, 4, 6, 4, 0),
  (0, true, 7, 16, 7, 16, 0),
  (4096, true, 11, 16, 11, 16, 0),
  (0, true, 8, 4, 8, 4, 0),
  (0, true, 9, 4, 9, 4, 0)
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

end FA_3.FlashAttnFwdCombine.ef7d5978bc.DRF
