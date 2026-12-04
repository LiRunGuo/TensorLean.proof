import FA2.flash_fwd_splitkv_combine_kernel.sm100_fe97c4e96a.Internal.DRF.Summary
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
open _ZN5flash32flash_fwd_splitkv_combine_kernelI23Flash_fwd_kernel_traitsILi128ELi64ELi128ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi128ELi4ES3_EELi4ELi3ELb1EEEvNS_16Flash_fwd_paramsE

namespace FA_2.flash_fwd_splitkv_combine_kernel.sm100_fe97c4e96a.DRF

private theorem sync_checked : summary.sync.checkUniformBarSync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_uniformBarSync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private def barIdxsTable : List (Option (List Nat)) := [some [0, 7]]
private def barPairsTable : List (Nat × Nat × Nat) := [(0,0,0), (0,0,1)]
private def barAccsTable : List (List (Nat × Bool) × List (Nat × Bool)) := [([(0,true)], []), ([], [(0,true)]), ([(1,true)], [(0,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)]), ([], [(0,true), (1,true)])]
private def ivTable : List (Option (ℤ × ℤ)) := [
  none, none, none, none,
  none, none, none, none
]
private def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,0), (1,4), (2,8), (3,12), (4,20), (5,24), (6,28), (7,32), (8,40), (9,44), (10,48), (11,52), (12,60), (13,64), (14,68), (15,72),
      (16,80), (17,84), (18,88), (19,92), (20,100), (21,104), (22,108), (23,112), (24,120), (25,124), (26,128), (27,132), (28,140), (29,144), (30,148), (31,152)
    ],
  [
      (0,0), (1,20), (2,40), (3,60), (4,80), (5,100), (6,120), (7,140), (8,4), (9,24), (10,44), (11,64), (12,84), (13,104), (14,124), (15,144),
      (16,8), (17,28), (18,48), (19,68), (20,88), (21,108), (22,128), (23,148), (24,12), (25,32), (26,52), (27,72), (28,92), (29,112), (30,132), (31,152)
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

end FA_2.flash_fwd_splitkv_combine_kernel.sm100_fe97c4e96a.DRF
