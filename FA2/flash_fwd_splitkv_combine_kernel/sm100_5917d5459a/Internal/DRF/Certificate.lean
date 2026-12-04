import FA2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.Internal.DRF.Summary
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
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi5ELb1EEEvNS_16Flash_fwd_paramsE

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.DRF

private theorem sync_checked : summary.sync.checkUniformBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_uniformBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [0, 11]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,0,1)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([], [(0,true)]), ([(1,true)], [(0,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  none, none, none, none,
  none, none, none, none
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
      (0,0), (1,20), (2,40), (3,60), (4,80), (5,100), (6,120), (7,140), (8,160), (9,180), (10,200), (11,220), (12,240), (13,260), (14,280), (15,300),
      (16,320), (17,340), (18,360), (19,380), (20,400), (21,420), (22,440), (23,460), (24,480), (25,500), (26,520), (27,540), (28,560), (29,580), (30,600), (31,620),
      (32,4), (33,24), (34,44), (35,64), (36,84), (37,104), (38,124), (39,144), (40,164), (41,184), (42,204), (43,224), (44,244), (45,264), (46,284), (47,304),
      (48,324), (49,344), (50,364), (51,384), (52,404), (53,424), (54,444), (55,464), (56,484), (57,504), (58,524), (59,544), (60,564), (61,584), (62,604), (63,624),
      (64,8), (65,28), (66,48), (67,68), (68,88), (69,108), (70,128), (71,148), (72,168), (73,188), (74,208), (75,228), (76,248), (77,268), (78,288), (79,308),
      (80,328), (81,348), (82,368), (83,388), (84,408), (85,428), (86,448), (87,468), (88,488), (89,508), (90,528), (91,548), (92,568), (93,588), (94,608), (95,628),
      (96,12), (97,32), (98,52), (99,72), (100,92), (101,112), (102,132), (103,152), (104,172), (105,192), (106,212), (107,232), (108,252), (109,272), (110,292), (111,312),
      (112,332), (113,352), (114,372), (115,392), (116,412), (117,432), (118,452), (119,472), (120,492), (121,512), (122,532), (123,552), (124,572), (125,592), (126,612), (127,632)
    ]
]
private def pureRepsTable : List (Nat × Nat) := [(0,0), (1,1), (2,1)]
private def pureTable : List (Option (ℤ × Nat)) := [some (0,0), some (0,1), some (0,1), none, none, none, none, none]
private def modRepsTable : List (Nat × ℤ × Nat × Nat) := []
private def modTable : List (List (Nat × Nat)) := List.replicate 8 []
private def disjTable : List (Nat × Bool × Nat × Nat × Nat × Nat × ℤ) := [
  (0, true, 0, 4, 0, 4, 0),
  (0, true, 1, 4, 1, 4, 0)
]

private def pairRuleRows : List (List TrackedPairRule) := [
  [.pureTidSelf, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0, .topBar0 true 0],
  [.readOnly, .splitTid (.pureTid) (.progOrder), .readOnly, .readOnly, .readOnly, .readOnly, .readOnly],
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

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_5917d5459a.DRF
