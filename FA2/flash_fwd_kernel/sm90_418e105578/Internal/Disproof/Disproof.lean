import FA2.flash_fwd_kernel.sm90_418e105578.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`FA2/unfiled/sliding_window_right_seqlen_q`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproof grounded directly in the real PTX-emitted `StructuralSummary`
(`FA-2/flash_fwd_kernel/418e105578/Disproof/Summary.lean`, `Is_local = true`, `kBlockM = 128`,
`kBlockN = 32`, `ntid = 128`).

## Root Cause (`flash_api.cpp:365`)
In `mha_fwd`, the host sets `if (window_size_right >= seqlen_k) { window_size_right = -1; }`
instead of checking `window_size_right >= seqlen_q`. When `seqlen_q > seqlen_k` (e.g.,
`seqlen_q = 256, seqlen_k = 16`) with `window_size_left = 16` and user-requested
`window_size_right = 200 ≥ seqlen_k = 16`, query rows `i ∈ [40, 127]` in CTA `⟨0, 0, 0⟩`
must attend keys `0..15` (`0 ≤ i + (seqlen_k - seqlen_q) + window_size_right = i - 40`), so
with the true `window_size_right = 200` (`L_spec`), real PTX executes the main attention loop
(`W[0]` at site 5448 and `R[7]` at site 400 fire; early-exit zeroing `W[68]` at site 286 does
not fire).

When the buggy host rewrites `window_size_right` to `-1` (`param[392] = 4294967295`, `L_bug`)
while keeping `Is_local = true` (`window_size_left = 16`), the real PTX `n_block_max` term
(`t29`) drops to `-2 ≤ n_block_min = 0` (`t33 = 0`), causing CTA `⟨0, 0, 0⟩` to skip all main
attention reads/writes (`W[0]` and `R[7]` evaluate to guard `0`) and execute the early-exit
zeroing branch (`W[68]` at site 286 evaluates to guard `1`), silently zeroing valid rows
`40..127`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN5flash16flash_fwd_kernelI23Flash_fwd_kernel_traitsILi128ELi128ELi32ELi4ELb0ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi128ELi32ELi4ES3_EELb0ELb0ELb1ELb0ELb0ELb1ELb0ELb0EEEvNS_16Flash_fwd_paramsE
open FA_2.flash_fwd_kernel.«418e105578».Disproof (summary)

namespace FA_2.flash_fwd_kernel.«418e105578».Disproof

private def mkParamList (wRight : ℤ) : List (Addr × Cell ℝ) := [
  (0,   ⟨.w64, .int 4096⟩),
  (8,   ⟨.w64, .int 4096⟩),
  (16,  ⟨.w64, .int 4096⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 128⟩),
  (56,  ⟨.w64, .int 128⟩),
  (64,  ⟨.w64, .int 128⟩),
  (72,  ⟨.w64, .int 32768⟩),
  (80,  ⟨.w64, .int 2048⟩),
  (88,  ⟨.w64, .int 2048⟩),
  (96,  ⟨.w32, .int 1⟩),
  (104, ⟨.w32, .int 1⟩),
  (112, ⟨.w64, .int 131072⟩),
  (128, ⟨.w64, .int 0⟩),
  (136, ⟨.w64, .int 128⟩),
  (144, ⟨.w64, .int 32768⟩),
  (160, ⟨.w64, .int 262144⟩),
  (176, ⟨.w32, .int 1⟩),
  (180, ⟨.w32, .int 256⟩),
  (184, ⟨.w32, .int 16⟩),
  (188, ⟨.w32, .int 0⟩),
  (212, ⟨.w32, .int 256⟩),
  (224, ⟨.w64, .int 0⟩),
  (232, ⟨.w64, .int 0⟩),
  (240, ⟨.w64, .int 0⟩),
  (248, ⟨.w64, .int 0⟩),
  (264, ⟨.w64, .int 0⟩),
  (388, ⟨.w32, .int 16⟩),
  (392, ⟨.w32, .int wRight⟩),
  (442, ⟨.w8,  .int 1⟩),
  (464, ⟨.w8,  .int 0⟩),
  (465, ⟨.w8,  .int 0⟩)
]

private def mkParamListInt (wRight : ℤ) : List (Nat × Width × ℤ) := [
  (0,   .w64, 4096),
  (8,   .w64, 4096),
  (16,  .w64, 4096),
  (24,  .w64, 0),
  (32,  .w64, 0),
  (40,  .w64, 0),
  (48,  .w64, 128),
  (56,  .w64, 128),
  (64,  .w64, 128),
  (72,  .w64, 32768),
  (80,  .w64, 2048),
  (88,  .w64, 2048),
  (96,  .w32, 1),
  (104, .w32, 1),
  (112, .w64, 131072),
  (128, .w64, 0),
  (136, .w64, 128),
  (144, .w64, 32768),
  (160, .w64, 262144),
  (176, .w32, 1),
  (180, .w32, 256),
  (184, .w32, 16),
  (188, .w32, 0),
  (212, .w32, 256),
  (224, .w64, 0),
  (232, .w64, 0),
  (240, .w64, 0),
  (248, .w64, 0),
  (264, .w64, 0),
  (388, .w32, 16),
  (392, .w32, wRight),
  (442, .w8,  1),
  (464, .w8,  0),
  (465, .w8,  0)
]

private def mkLaunch (wRight : ℤ) : Launch ℝ := {
  param := writeParams (mkParamList wRight)
  nctaid := ⟨2, 1, 1⟩
  ntid := some ⟨128, 1, 1⟩
}

/-- Correct launch (`window_size_right = 200 ≥ seqlen_k = 16`, `seqlen_q = 256`, `window_size_left = 16`). -/
def L_spec : Launch ℝ := mkLaunch 200

/-- Host-buggy launch (`flash_api.cpp:365` clamps `window_size_right` to `-1 = 4294967295`
because `200 ≥ seqlen_k = 16`, ignoring `seqlen_q = 256`). -/
def L_bug : Launch ℝ := mkLaunch 4294967295

private theorem hparams_spec : ∀ p ∈ mkParamListInt 200,
    MemRead.load L_spec.param p.1 p.2.1 = some (.int p.2.2) := by
  intro p hp
  have h1 : ∀ a, L_spec.param.rd a = (mkParamList 200).lookup a :=
    rd_writeParams_lookup (mkParamList 200)
  simp only [mkParamListInt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    exact load_of_rd_some (h1 _)

private theorem hparams_bug : ∀ p ∈ mkParamListInt 4294967295,
    MemRead.load L_bug.param p.1 p.2.1 = some (.int p.2.2) := by
  intro p hp
  have h1 : ∀ a, L_bug.param.rd a = (mkParamList 4294967295).lookup a :=
    rd_writeParams_lookup (mkParamList 4294967295)
  simp only [mkParamListInt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    exact load_of_rd_some (h1 _)

private theorem launchFits_mk (wRight : ℤ) (hw0 : 0 ≤ wRight) (hwlt : wRight < 2 ^ 32) :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block (mkLaunch wRight) := by
  refine ⟨rfl, rfl, by simp [mkLaunch], by simp [mkLaunch], by simp [mkLaunch], fun p hp => ?_⟩
  have h1 : ∀ a, (mkLaunch wRight).param.rd a = (mkParamList wRight).lookup a :=
    rd_writeParams_lookup (mkParamList wRight)
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  all_goals
    first
    | exact Or.inl (paramFits_of_rd_int (h1 _) (by decide) (by decide))
    | exact Or.inl (paramFits_of_rd_int (h1 _) hw0 hwlt)

/-- Both `L_spec` and `L_bug` satisfy `summary.LaunchFits (memSpec (𝕜 := ℝ)).block`. -/
theorem launchFits_spec_and_bug :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_spec ∧
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L_bug :=
  ⟨launchFits_mk 200 (by decide) (by decide),
   launchFits_mk 4294967295 (by decide) (by decide)⟩

/-- Under the real PTX-emitted `summary` (`418e105578`), passing the true `window_size_right = 200`
(`L_spec`) executes the main attention path in CTA `⟨0, 0, 0⟩`, `tid = 0` (`W[0]` LSE write at
site 5448 and `R[7]` Q read at site 400 fire; early-exit zeroing `W[68]` at site 286 does NOT fire),
whereas the host-buggy `window_size_right = -1` (`L_bug`, from `flash_api.cpp:365`) causes real PTX
to skip the main attention loop (`W[0]` and `R[7]` guards become `0`) and execute the early-exit
zeroing branch (`W[68]` guard becomes `1`). -/
theorem disproof_sliding_window_right_seqlen_q :
    ∃ (wMain wZero : WriteEventSummary) (rMain : ReadEventSummary),
      wMain ∈ summary.writes ∧ wZero ∈ summary.writes ∧ rMain ∈ summary.reads ∧
      wMain.site = 5448 ∧ wZero.site = 286 ∧ rMain.site = 400 ∧
      -- Under true window_size_right = 200, main attention executes and early-exit zeroing does not:
      evalInt (cutIterEnv zeroCutVal L_spec ⟨0, 0, 0⟩ 0 wMain.loop 0) Mem.empty wMain.guard = some 1 ∧
      evalInt (cutIterEnv zeroCutVal L_spec ⟨0, 0, 0⟩ 0 rMain.loop 0) Mem.empty rMain.guard = some 1 ∧
      evalInt (cutIterEnv zeroCutVal L_spec ⟨0, 0, 0⟩ 0 wZero.loop 0) Mem.empty wZero.guard = some 0 ∧
      -- Under host-buggy window_size_right = -1, main attention is skipped and early-exit zeroing fires:
      evalInt (cutIterEnv zeroCutVal L_bug ⟨0, 0, 0⟩ 0 wMain.loop 0) Mem.empty wMain.guard = some 0 ∧
      evalInt (cutIterEnv zeroCutVal L_bug ⟨0, 0, 0⟩ 0 rMain.loop 0) Mem.empty rMain.guard = some 0 ∧
      evalInt (cutIterEnv zeroCutVal L_bug ⟨0, 0, 0⟩ 0 wZero.loop 0) Mem.empty wZero.guard = some 1 := by
  refine ⟨summary.writes[0], summary.writes[68], summary.reads[7],
    List.getElem_mem .., List.getElem_mem .., List.getElem_mem ..,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact evalInt_of_mkConcreteEnv (iterOpt := none) (fun _ h => nomatch h) hparams_spec (by decide)
  · exact evalInt_of_mkConcreteEnv (iterOpt := none) (fun _ h => nomatch h) hparams_spec (by decide)
  · exact evalInt_of_mkConcreteEnv (iterOpt := none) (fun _ h => nomatch h) hparams_spec (by decide)
  · exact evalInt_of_mkConcreteEnv (iterOpt := none) (fun _ h => nomatch h) hparams_bug (by decide)
  · exact evalInt_of_mkConcreteEnv (iterOpt := none) (fun _ h => nomatch h) hparams_bug (by decide)
  · exact evalInt_of_mkConcreteEnv (iterOpt := none) (fun _ h => nomatch h) hparams_bug (by decide)

#print axioms launchFits_spec_and_bug
#print axioms disproof_sliding_window_right_seqlen_q

end FA_2.flash_fwd_kernel.«418e105578».Disproof
