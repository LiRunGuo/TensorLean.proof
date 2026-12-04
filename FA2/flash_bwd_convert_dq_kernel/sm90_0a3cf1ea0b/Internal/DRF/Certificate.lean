import FA2.flash_bwd_convert_dq_kernel.sm90_0a3cf1ea0b.Internal.DRF.Summary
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
open _ZN5flash27flash_bwd_convert_dq_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi128ELi8ELi2ELi4ELi2ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi8ES3_EEEEvNS_16Flash_bwd_paramsEi

namespace FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».DRF

private theorem sync_checked : summary.sync.checkUniformBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_uniformBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [0]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([(0,true)], []), ([], [(0,true)]), ([], [(0,true)]), ([], [(0,true)]), ([], [(0,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  some (0, 3068), some (1024, 4092), some (64, 3004), some (1088, 4028),
  some (4096, 7164), some (5120, 8188), some (4160, 7100), some (5184, 8124),
  some (8192, 11260), some (9216, 12284), some (8256, 11196), some (9280, 12220),
  some (12288, 15356), some (13312, 16380), some (12352, 15292), some (13376, 16316),
  none, none, none, none
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,0), (1,4), (2,8), (3,12), (4,144), (5,148), (6,152), (7,156), (8,288), (9,292), (10,296), (11,300), (12,432), (13,436), (14,440), (15,444),
      (16,576), (17,580), (18,584), (19,588), (20,720), (21,724), (22,728), (23,732), (24,864), (25,868), (26,872), (27,876), (28,1008), (29,1012), (30,1016), (31,1020),
      (32,2048), (33,2052), (34,2056), (35,2060), (36,2192), (37,2196), (38,2200), (39,2204), (40,2336), (41,2340), (42,2344), (43,2348), (44,2480), (45,2484), (46,2488), (47,2492),
      (48,2624), (49,2628), (50,2632), (51,2636), (52,2768), (53,2772), (54,2776), (55,2780), (56,2912), (57,2916), (58,2920), (59,2924), (60,3056), (61,3060), (62,3064), (63,3068),
      (64,16), (65,20), (66,24), (67,28), (68,128), (69,132), (70,136), (71,140), (72,304), (73,308), (74,312), (75,316), (76,416), (77,420), (78,424), (79,428),
      (80,592), (81,596), (82,600), (83,604), (84,704), (85,708), (86,712), (87,716), (88,880), (89,884), (90,888), (91,892), (92,992), (93,996), (94,1000), (95,1004),
      (96,2064), (97,2068), (98,2072), (99,2076), (100,2176), (101,2180), (102,2184), (103,2188), (104,2352), (105,2356), (106,2360), (107,2364), (108,2464), (109,2468), (110,2472), (111,2476),
      (112,2640), (113,2644), (114,2648), (115,2652), (116,2752), (117,2756), (118,2760), (119,2764), (120,2928), (121,2932), (122,2936), (123,2940), (124,3040), (125,3044), (126,3048), (127,3052),
      (128,32), (129,36), (130,40), (131,44), (132,176), (133,180), (134,184), (135,188), (136,256), (137,260), (138,264), (139,268), (140,400), (141,404), (142,408), (143,412),
      (144,608), (145,612), (146,616), (147,620), (148,752), (149,756), (150,760), (151,764), (152,832), (153,836), (154,840), (155,844), (156,976), (157,980), (158,984), (159,988),
      (160,2080), (161,2084), (162,2088), (163,2092), (164,2224), (165,2228), (166,2232), (167,2236), (168,2304), (169,2308), (170,2312), (171,2316), (172,2448), (173,2452), (174,2456), (175,2460),
      (176,2656), (177,2660), (178,2664), (179,2668), (180,2800), (181,2804), (182,2808), (183,2812), (184,2880), (185,2884), (186,2888), (187,2892), (188,3024), (189,3028), (190,3032), (191,3036),
      (192,48), (193,52), (194,56), (195,60), (196,160), (197,164), (198,168), (199,172), (200,272), (201,276), (202,280), (203,284), (204,384), (205,388), (206,392), (207,396),
      (208,624), (209,628), (210,632), (211,636), (212,736), (213,740), (214,744), (215,748), (216,848), (217,852), (218,856), (219,860), (220,960), (221,964), (222,968), (223,972),
      (224,2096), (225,2100), (226,2104), (227,2108), (228,2208), (229,2212), (230,2216), (231,2220), (232,2320), (233,2324), (234,2328), (235,2332), (236,2432), (237,2436), (238,2440), (239,2444),
      (240,2672), (241,2676), (242,2680), (243,2684), (244,2784), (245,2788), (246,2792), (247,2796), (248,2896), (249,2900), (250,2904), (251,2908), (252,3008), (253,3012), (254,3016), (255,3020)
    ],
  [
      (0,64), (1,68), (2,72), (3,76), (4,208), (5,212), (6,216), (7,220), (8,352), (9,356), (10,360), (11,364), (12,496), (13,500), (14,504), (15,508),
      (16,512), (17,516), (18,520), (19,524), (20,656), (21,660), (22,664), (23,668), (24,800), (25,804), (26,808), (27,812), (28,944), (29,948), (30,952), (31,956),
      (32,2112), (33,2116), (34,2120), (35,2124), (36,2256), (37,2260), (38,2264), (39,2268), (40,2400), (41,2404), (42,2408), (43,2412), (44,2544), (45,2548), (46,2552), (47,2556),
      (48,2560), (49,2564), (50,2568), (51,2572), (52,2704), (53,2708), (54,2712), (55,2716), (56,2848), (57,2852), (58,2856), (59,2860), (60,2992), (61,2996), (62,3000), (63,3004),
      (64,80), (65,84), (66,88), (67,92), (68,192), (69,196), (70,200), (71,204), (72,368), (73,372), (74,376), (75,380), (76,480), (77,484), (78,488), (79,492),
      (80,528), (81,532), (82,536), (83,540), (84,640), (85,644), (86,648), (87,652), (88,816), (89,820), (90,824), (91,828), (92,928), (93,932), (94,936), (95,940),
      (96,2128), (97,2132), (98,2136), (99,2140), (100,2240), (101,2244), (102,2248), (103,2252), (104,2416), (105,2420), (106,2424), (107,2428), (108,2528), (109,2532), (110,2536), (111,2540),
      (112,2576), (113,2580), (114,2584), (115,2588), (116,2688), (117,2692), (118,2696), (119,2700), (120,2864), (121,2868), (122,2872), (123,2876), (124,2976), (125,2980), (126,2984), (127,2988),
      (128,96), (129,100), (130,104), (131,108), (132,240), (133,244), (134,248), (135,252), (136,320), (137,324), (138,328), (139,332), (140,464), (141,468), (142,472), (143,476),
      (144,544), (145,548), (146,552), (147,556), (148,688), (149,692), (150,696), (151,700), (152,768), (153,772), (154,776), (155,780), (156,912), (157,916), (158,920), (159,924),
      (160,2144), (161,2148), (162,2152), (163,2156), (164,2288), (165,2292), (166,2296), (167,2300), (168,2368), (169,2372), (170,2376), (171,2380), (172,2512), (173,2516), (174,2520), (175,2524),
      (176,2592), (177,2596), (178,2600), (179,2604), (180,2736), (181,2740), (182,2744), (183,2748), (184,2816), (185,2820), (186,2824), (187,2828), (188,2960), (189,2964), (190,2968), (191,2972),
      (192,112), (193,116), (194,120), (195,124), (196,224), (197,228), (198,232), (199,236), (200,336), (201,340), (202,344), (203,348), (204,448), (205,452), (206,456), (207,460),
      (208,560), (209,564), (210,568), (211,572), (212,672), (213,676), (214,680), (215,684), (216,784), (217,788), (218,792), (219,796), (220,896), (221,900), (222,904), (223,908),
      (224,2160), (225,2164), (226,2168), (227,2172), (228,2272), (229,2276), (230,2280), (231,2284), (232,2384), (233,2388), (234,2392), (235,2396), (236,2496), (237,2500), (238,2504), (239,2508),
      (240,2608), (241,2612), (242,2616), (243,2620), (244,2720), (245,2724), (246,2728), (247,2732), (248,2832), (249,2836), (250,2840), (251,2844), (252,2944), (253,2948), (254,2952), (255,2956)
    ]
]
private def pureDag : SymDag := #[
  SymDagNode.var (PtxSem.Symbolic.Var.tid),
  SymDagNode.const 31,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 0 1,
  SymDagNode.const 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 2 3,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 0 4,
  SymDagNode.const 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 5 6,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 7 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 7 8,
  SymDagNode.const 2097150,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 9 10,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 7 11,
  SymDagNode.const 10,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 12 13,
  SymDagNode.const 30,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 2 15,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 0 16,
  SymDagNode.const 1073741820,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 17 18,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 0 19,
  SymDagNode.const 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 20 21,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 22,
  SymDagNode.const 2,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 17 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 17 1,
  SymDagNode.const 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 26 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 25 28,
  SymDagNode.const 4294967288,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 29 30,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.sub)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 25 31,
  SymDagNode.const 6,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 32 33,
  SymDagNode.const 448,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 34 35,
  SymDagNode.const 26,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 2 37,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 0 38,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 39 33,
  SymDagNode.const 3,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 41,
  SymDagNode.const 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 42 43,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 36 44,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 36 41,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 45 46,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 23 47,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 48 21,
  SymDagNode.const 4,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 32 50,
  SymDagNode.const 0,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 51 52,
  SymDagNode.const 64,
  SymDagNode.const 4294967232,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 53 54 55,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 49 56
]
private def dagGroupsTable : List (Nat × List (Nat × Nat × Nat)) := [(0, [(0,49,0), (2,57,1)])]
private def pureRepsTable : List (Nat × Nat) := []
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), some (1024,0), some (0,1), some (1024,1), some (4096,0), some (5120,0), some (4096,1), some (5120,1), some (8192,0), some (9216,0), some (8192,1), some (9216,1), some (12288,0), some (13312,0), some (12288,1), some (13312,1), none, none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := []
private def modTable : List (List (Nat × Nat)) := List.replicate 20 []
private def disjTable : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ) := [
  (0, true, 0, 4, 0, 4, 0),
  (0, false, 0, 4, 0, 4, 1024),
  (0, false, 0, 4, 1, 4, 0),
  (0, false, 0, 4, 1, 4, 1024),
  (0, false, 0, 4, 1, 4, 4294966272),
  (0, true, 1, 4, 1, 4, 0),
  (0, false, 1, 4, 1, 4, 1024)
]

private def pairRuleRows : List (List TrackedPairRule) := [
  [.pureTidSelf, .pureTidAll, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .intervalDisj, .intervalDisj, .intervalDisj, .intervalDisj, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .pureTidAll, .pureTidAll, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .pureTidAll, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .pureTidAll, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.pureTidSelf, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.readOnly, .readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly, .readOnly],
  [.readOnly, .readOnly],
  [.readOnly]
]

private theorem tables_bar_checked : checkPrecompBarTable summary barIdxsTable barPairsTable barAccsTable = true := by decide
private theorem tables_iv_checked : checkPrecompIntervals summary ivTable = true := by decide
private theorem tables_pure_checked : checkPrecompPureAddrsDag summary pureDag addrPool dagGroupsTable pureRepsTable pureTable = true := by decide
private theorem tables_mod_checked : checkPrecompModAddrs summary addrPool modRepsTable modTable = true := by decide
private theorem tables_disj_checked : checkPrecompDisj addrPool disjTable = true := by decide
private theorem shared_rules_checked : summary.checkTrackedPairRows barPairsTable barAccsTable ivTable addrPool pureTable modTable disjTable pairRuleRows = true := by decide

/-- Intra-CTA shared-memory Data-Race-Freedom proved directly via `SyncModel.Before`
(real synchronization happens-before from `cta_sync_deadlock_free`) and general disjointness. -/
theorem shared_drf :
    summary.TrackedSharedDRF (memSpec (𝕜 := ℝ)) params binding :=
  summary.trackedSharedDRF_of_rows_dag cta_sync_deadlock_free
    tables_bar_checked tables_iv_checked tables_pure_checked tables_mod_checked tables_disj_checked shared_rules_checked

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide

private theorem written_views_eq : (summary.globalWrites.map (·.elem.view)).eraseDups = [0] := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      DrfSummary.outputsBuffersDisjointWithInputs (memSpec (𝕜 := 𝕜)).stateViews.outputs [0] layout.inputs layout.outputs = true := by
  intro sz layout hlay
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_convert_dq_kernel_spec] at sz hlay ⊢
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
    dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_convert_dq_kernel_spec]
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

end FA_2.flash_bwd_convert_dq_kernel.«0a3cf1ea0b».DRF
