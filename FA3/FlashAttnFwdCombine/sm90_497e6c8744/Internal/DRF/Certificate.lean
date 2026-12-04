import FA3.FlashAttnFwdCombine.sm90_497e6c8744.Internal.DRF.Summary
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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi8EEENS5_ILi128EEEEEELi5ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE

namespace FA_3.FlashAttnFwdCombine.«497e6c8744».DRF

private theorem sync_checked : summary.sync.checkBarSyncCpAsync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_barSyncCpAsync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [4, 10, 26], some [0, 6, 22]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,1,0), (0,0,1), (0,1,1), (0,0,2), (1,0,1), (0,1,2), (1,0,2), (1,1,1), (1,1,2)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([(0,true)], []), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  some (17440, 17440), some (17448, 17448), some (17440, 17440), some (0, 1020),
  some (0, 1020), some (1056, 5136), some (5152, 9232), some (9248, 13328),
  some (0, 1020), some (0, 1020), some (1024, 1052), some (1024, 1052),
  some (0, 1020), some (13344, 17424), some (1056, 5136), some (0, 1020),
  some (1056, 5136), some (5152, 9232), some (0, 1020), some (5152, 9232),
  some (9248, 13328), some (0, 1020), some (9248, 13328), some (13344, 17424),
  some (0, 1020), some (1056, 17424), some (1056, 13328), some (17440, 17440),
  some (0, 1020), some (0, 1020), some (1056, 5136), some (5152, 9232),
  some (9248, 13328), some (0, 1020), some (0, 1020), some (1024, 1052),
  some (1024, 1052), some (0, 1020), some (13344, 17424), some (1056, 5136),
  some (0, 1020), some (1056, 5136), some (5152, 9232), some (0, 1020),
  some (5152, 9232), some (9248, 13328), some (0, 1020), some (9248, 13328),
  some (13344, 17424), some (0, 1020), some (1056, 17424), some (1056, 13328)
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,17440)
    ],
  [
      (0,17448)
    ],
  [
      (0,0), (1,4), (2,8), (3,12), (4,16), (5,20), (6,24), (7,28), (8,32), (9,36), (10,40), (11,44), (12,48), (13,52), (14,56), (15,60),
      (16,64), (17,68), (18,72), (19,76), (20,80), (21,84), (22,88), (23,92), (24,96), (25,100), (26,104), (27,108), (28,112), (29,116), (30,120), (31,124)
    ],
  [
      (0,0), (1,16), (2,32), (3,48), (4,64), (5,80), (6,96), (7,112), (8,128), (9,144), (10,160), (11,176), (12,192), (13,208), (14,224), (15,240),
      (16,256), (17,272), (18,288), (19,304), (20,320), (21,336), (22,352), (23,368), (24,384), (25,400), (26,416), (27,432), (28,448), (29,464), (30,480), (31,496)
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
      (0,1056), (1,1072), (2,1088), (3,1104), (4,1120), (5,1136), (6,1152), (7,1168), (8,1184), (9,1200), (10,1216), (11,1232), (12,1248), (13,1264), (14,1280), (15,1296),
      (16,1312), (17,1328), (18,1344), (19,1360), (20,1376), (21,1392), (22,1408), (23,1424), (24,1440), (25,1456), (26,1472), (27,1488), (28,1504), (29,1520), (30,1536), (31,1552)
    ],
  [
      (32,1568), (33,1584), (34,1600), (35,1616), (36,1632), (37,1648), (38,1664), (39,1680), (40,1696), (41,1712), (42,1728), (43,1744), (44,1760), (45,1776), (46,1792), (47,1808),
      (48,1824), (49,1840), (50,1856), (51,1872), (52,1888), (53,1904), (54,1920), (55,1936), (56,1952), (57,1968), (58,1984), (59,2000), (60,2016), (61,2032), (62,2048), (63,2064),
      (64,2080), (65,2096), (66,2112), (67,2128), (68,2144), (69,2160), (70,2176), (71,2192), (72,2208), (73,2224), (74,2240), (75,2256), (76,2272), (77,2288), (78,2304), (79,2320),
      (80,2336), (81,2352), (82,2368), (83,2384), (84,2400), (85,2416), (86,2432), (87,2448), (88,2464), (89,2480), (90,2496), (91,2512), (92,2528), (93,2544), (94,2560), (95,2576),
      (96,2592), (97,2608), (98,2624), (99,2640), (100,2656), (101,2672), (102,2688), (103,2704), (104,2720), (105,2736), (106,2752), (107,2768), (108,2784), (109,2800), (110,2816), (111,2832),
      (112,2848), (113,2864), (114,2880), (115,2896), (116,2912), (117,2928), (118,2944), (119,2960), (120,2976), (121,2992), (122,3008), (123,3024), (124,3040), (125,3056), (126,3072), (127,3088),
      (128,3104), (129,3120), (130,3136), (131,3152), (132,3168), (133,3184), (134,3200), (135,3216), (136,3232), (137,3248), (138,3264), (139,3280), (140,3296), (141,3312), (142,3328), (143,3344),
      (144,3360), (145,3376), (146,3392), (147,3408), (148,3424), (149,3440), (150,3456), (151,3472), (152,3488), (153,3504), (154,3520), (155,3536), (156,3552), (157,3568), (158,3584), (159,3600),
      (160,3616), (161,3632), (162,3648), (163,3664), (164,3680), (165,3696), (166,3712), (167,3728), (168,3744), (169,3760), (170,3776), (171,3792), (172,3808), (173,3824), (174,3840), (175,3856),
      (176,3872), (177,3888), (178,3904), (179,3920), (180,3936), (181,3952), (182,3968), (183,3984), (184,4000), (185,4016), (186,4032), (187,4048), (188,4064), (189,4080), (190,0), (191,16),
      (192,32), (193,48), (194,64), (195,80), (196,96), (197,112), (198,128), (199,144), (200,160), (201,176), (202,192), (203,208), (204,224), (205,240), (206,256), (207,272),
      (208,288), (209,304), (210,320), (211,336), (212,352), (213,368), (214,384), (215,400), (216,416), (217,432), (218,448), (219,464), (220,480), (221,496), (222,512), (223,528),
      (224,544), (225,560), (226,576), (227,592), (228,608), (229,624), (230,640), (231,656), (232,672), (233,688), (234,704), (235,720), (236,736), (237,752), (238,768), (239,784),
      (240,800), (241,816), (242,832), (243,848), (244,864), (245,880), (246,896), (247,912), (248,928), (249,944), (250,960), (251,976), (252,992), (253,1008), (254,1024), (255,1040)
    ]
]
private def pureRepsTable : List (Nat × Nat) := [(0,0), (1,1), (3,2), (5,3), (8,4), (10,5), (28,6), (30,7), (33,8), (35,9)]
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), some (0,1), none, some (0,2), some (0,2), some (1056,3), some (5152,3), some (9248,3), some (0,4), some (0,4), some (1024,5), none, none, some (13344,3), some (1056,3), none, some (1056,3), some (5152,3), none, some (5152,3), some (9248,3), none, some (9248,3), some (13344,3), none, none, none, none, some (0,6), some (0,6), some (1056,7), some (5152,7), some (9248,7), some (0,8), some (0,8), some (1024,9), none, none, some (13344,7), some (1056,7), none, some (1056,7), some (5152,7), none, some (5152,7), some (9248,7), none, some (9248,7), some (13344,7), none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := [(4096,1056,5,10), (4096,1056,25,10), (4096,1056,26,10), (4096,1056,30,11), (4096,1056,50,11), (4096,1056,51,11)]
private def modTable : List (List (Nat × Nat)) := [[], [], [], [], [], [(4096,10)], [(4096,10)], [(4096,10)], [], [], [], [], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [(4096,10)], [(4096,10)], [], [], [], [(4096,11)], [(4096,11)], [(4096,11)], [], [], [], [], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)], [], [(4096,11)], [(4096,11)]]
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
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.splitTid (.pureTid) (.progOrder), .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.readOnly, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 true 1, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 true 1, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly],
  [.splitTid (.pureTid) (.progOrder), .splitTid (.pureTid) (.guardContra), .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .splitTid (.pureTid) (.progOrder), .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .pureTidAll, .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .pureTidAll, .intervalDisj, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.splitTid (.pureTid) (.progOrder), .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2, .topBar0 true 2],
  [.readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpSameLoop true 0 4), .intervalDisj, .splitTid (.pureTidMod 4096) (.cpLoopSelfToAfter true), .intervalDisj, .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .pureTidAll, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 0 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 0 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .pureTidAll, .intervalDisj, .intervalDisj, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .pureTidAll, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 1 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 1 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .pureTidAll, .intervalDisj, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .splitTid (.pureTid) (.cpSameLoop false 1 4), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .pureTidAll, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTid) (.cpSameLoop true 1 4), .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 2 4), .splitTid (.pureTidMod 4096) (.cpPrevLoopToNextLoop true 2 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .pureTidAll, .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .pureTidAll, .intervalDisj, .pureTidAll, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.progOrder), .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .pureTidAll, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .intervalDisj, .readOnly],
  [.splitTid (.pureTidMod 4096) (.cpSameLoop true 3 4), .splitTid (.pureTidMod 4096) (.cpSameLoop true 3 4), .topBar0 false 1, .cpTopBar0 false 1, .topBar0 false 1, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .topBar0 false 2, .topBar0 false 2, .topBar0 false 2, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .intervalDisj, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups)],
  [.readOnly, .readOnly, .cpTopBar0 false 1, .topBar0 false 1, .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .topBar0 false 2, .topBar0 false 2, .readOnly, .readOnly, .intervalDisj, .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly, .readOnly, .splitTid (.pureTidMod 4096) (.diffGroups), .readOnly],
  [.readOnly, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .readOnly, .topBar0 true 1, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly, .readOnly, .topBar0 true 1, .readOnly],
  [.splitTid (.pureTid) (.progOrder), .splitTid (.pureTid) (.guardContra), .intervalDisj, .intervalDisj, .intervalDisj, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1, .cpTopBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1, .topBar0 true 1],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 0 4)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 1 4)],
  [.splitTid (.pureTid) (.progOrder), .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .splitTid (.pureTid) (.cpTopToLoop true 0 4), .intervalDisj, .intervalDisj, .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4), .splitTid (.pureTidMod 4096) (.cpTopToLoop true 2 4)],
  [.readOnly, .splitTid (.pureTid) (.progOrder), .intervalDisj, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly, .readOnly, .topBar0 true 2, .readOnly],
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

end FA_3.FlashAttnFwdCombine.«497e6c8744».DRF
