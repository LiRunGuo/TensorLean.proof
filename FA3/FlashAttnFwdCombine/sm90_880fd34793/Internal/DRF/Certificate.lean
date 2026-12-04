import FA3.FlashAttnFwdCombine.sm90_880fd34793.Internal.DRF.Summary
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
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb1ENS_10bfloat16_tEfNS_4arch4Sm90EEEEEvNT_6ParamsE

namespace FA_3.FlashAttnFwdCombine.«880fd34793».DRF

private theorem sync_checked : summary.sync.checkBarSyncCpAsync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_barSyncCpAsync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [4, 10, 23], some [0, 6, 19]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,1,0), (0,0,1), (0,1,1), (0,0,2), (1,0,1), (0,1,2), (1,0,2), (1,1,1), (1,1,2)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([(0,true)], []), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([(1,false)], [(0,true)]), ([(1,true)], [(0,false)]), ([(1,true)], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([], [(0,false)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([(2,true)], [(0,false), (1,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)]), ([], [(0,false), (1,true), (2,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  some (17472, 17472), some (17480, 17480), some (17472, 17472), some (0, 1020),
  some (0, 1020), some (1088, 5168), some (5184, 9264), some (9280, 13360),
  some (0, 1020), some (0, 1020), some (1024, 1084), some (1024, 1084),
  some (0, 1020), some (13376, 17456), some (1088, 5168), some (0, 1020),
  some (1088, 5168), some (5184, 9264), some (0, 1020), some (5184, 9264),
  some (9280, 13360), some (0, 1020), some (9280, 13360), some (13376, 17456),
  some (0, 1020), some (1088, 17456), some (1088, 13360), some (17472, 17472),
  some (0, 1020), some (0, 1020), some (1088, 5168), some (5184, 9264),
  some (9280, 13360), some (0, 1020), some (0, 1020), some (1024, 1084),
  some (1024, 1084), some (0, 1020), some (13376, 17456), some (1088, 5168),
  some (0, 1020), some (1088, 5168), some (5184, 9264), some (0, 1020),
  some (5184, 9264), some (9280, 13360), some (0, 1020), some (9280, 13360),
  some (13376, 17456), some (0, 1020), some (1088, 17456), some (1088, 13360)
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,17472)
    ],
  [
      (0,17480)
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
      (0,1088), (1,1104), (2,1120), (3,1136), (4,1152), (5,1168), (6,1184), (7,1200), (8,1216), (9,1232), (10,1248), (11,1264), (12,1280), (13,1296), (14,1312), (15,1328),
      (16,1344), (17,1360), (18,1376), (19,1392), (20,1408), (21,1424), (22,1440), (23,1456), (24,1472), (25,1488), (26,1504), (27,1520), (28,1536), (29,1552), (30,1568), (31,1584)
    ],
  [
      (32,1600), (33,1616), (34,1632), (35,1648), (36,1664), (37,1680), (38,1696), (39,1712), (40,1728), (41,1744), (42,1760), (43,1776), (44,1792), (45,1808), (46,1824), (47,1840),
      (48,1856), (49,1872), (50,1888), (51,1904), (52,1920), (53,1936), (54,1952), (55,1968), (56,1984), (57,2000), (58,2016), (59,2032), (60,2048), (61,2064), (62,2080), (63,2096),
      (64,2112), (65,2128), (66,2144), (67,2160), (68,2176), (69,2192), (70,2208), (71,2224), (72,2240), (73,2256), (74,2272), (75,2288), (76,2304), (77,2320), (78,2336), (79,2352),
      (80,2368), (81,2384), (82,2400), (83,2416), (84,2432), (85,2448), (86,2464), (87,2480), (88,2496), (89,2512), (90,2528), (91,2544), (92,2560), (93,2576), (94,2592), (95,2608),
      (96,2624), (97,2640), (98,2656), (99,2672), (100,2688), (101,2704), (102,2720), (103,2736), (104,2752), (105,2768), (106,2784), (107,2800), (108,2816), (109,2832), (110,2848), (111,2864),
      (112,2880), (113,2896), (114,2912), (115,2928), (116,2944), (117,2960), (118,2976), (119,2992), (120,3008), (121,3024), (122,3040), (123,3056), (124,3072), (125,3088), (126,3104), (127,3120),
      (128,3136), (129,3152), (130,3168), (131,3184), (132,3200), (133,3216), (134,3232), (135,3248), (136,3264), (137,3280), (138,3296), (139,3312), (140,3328), (141,3344), (142,3360), (143,3376),
      (144,3392), (145,3408), (146,3424), (147,3440), (148,3456), (149,3472), (150,3488), (151,3504), (152,3520), (153,3536), (154,3552), (155,3568), (156,3584), (157,3600), (158,3616), (159,3632),
      (160,3648), (161,3664), (162,3680), (163,3696), (164,3712), (165,3728), (166,3744), (167,3760), (168,3776), (169,3792), (170,3808), (171,3824), (172,3840), (173,3856), (174,3872), (175,3888),
      (176,3904), (177,3920), (178,3936), (179,3952), (180,3968), (181,3984), (182,4000), (183,4016), (184,4032), (185,4048), (186,4064), (187,4080), (188,0), (189,16), (190,32), (191,48),
      (192,64), (193,80), (194,96), (195,112), (196,128), (197,144), (198,160), (199,176), (200,192), (201,208), (202,224), (203,240), (204,256), (205,272), (206,288), (207,304),
      (208,320), (209,336), (210,352), (211,368), (212,384), (213,400), (214,416), (215,432), (216,448), (217,464), (218,480), (219,496), (220,512), (221,528), (222,544), (223,560),
      (224,576), (225,592), (226,608), (227,624), (228,640), (229,656), (230,672), (231,688), (232,704), (233,720), (234,736), (235,752), (236,768), (237,784), (238,800), (239,816),
      (240,832), (241,848), (242,864), (243,880), (244,896), (245,912), (246,928), (247,944), (248,960), (249,976), (250,992), (251,1008), (252,1024), (253,1040), (254,1056), (255,1072)
    ]
]
private def pureRepsTable : List (Nat × Nat) := [(0,0), (1,1), (3,2), (5,3), (8,4), (10,5), (28,6), (30,7), (33,8), (35,9)]
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), some (0,1), none, some (0,2), some (0,2), some (1088,3), some (5184,3), some (9280,3), some (0,4), some (0,4), some (1024,5), none, none, some (13376,3), some (1088,3), none, some (1088,3), some (5184,3), none, some (5184,3), some (9280,3), none, some (9280,3), some (13376,3), none, none, none, none, some (0,6), some (0,6), some (1088,7), some (5184,7), some (9280,7), some (0,8), some (0,8), some (1024,9), none, none, some (13376,7), some (1088,7), none, some (1088,7), some (5184,7), none, some (5184,7), some (9280,7), none, some (9280,7), some (13376,7), none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := [(4096,1088,5,10), (4096,1088,25,10), (4096,1088,26,10), (4096,1088,30,11), (4096,1088,50,11), (4096,1088,51,11)]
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

end FA_3.FlashAttnFwdCombine.«880fd34793».DRF
