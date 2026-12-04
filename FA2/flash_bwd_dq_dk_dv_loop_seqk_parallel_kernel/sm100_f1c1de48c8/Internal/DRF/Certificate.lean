import FA2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_f1c1de48c8.Internal.DRF.Summary
import Reconstruct.SummaryTactic
import Reconstruct.DlfDrf.ProofTrack
import Reconstruct.DlfDrf.TrackedDrf
import Reconstruct.DlfDrf.BarSyncLoopDrf
import Reconstruct.DlfDrf.NestedBarLoopDrf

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
open _ZN5flash44flash_bwd_dq_dk_dv_loop_seqk_parallel_kernelI23Flash_bwd_kernel_traitsILi128ELi64ELi64ELi8ELi4ELi2ELi2ELb1ELb0EN7cutlass10bfloat16_tE19Flash_kernel_traitsILi128ELi64ELi64ELi8ES3_EELb0ELb0ELb0ELb0ELb1ELb1ELb0EEEvNS_16Flash_bwd_paramsE

namespace FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_f1c1de48c8.DRF

/-- Host-enforced positive query length (`flash_api.cpp:992` `seqlen_q > 0`):
on `Is_even_MN = true` instances, `flash_bwd_kernel.h:333` omits the `m_block < m_block_min`
early-exit guard (`Is_local || !Is_even_MN` is `false`), so `seqlen_q = 0` issues the prologue
`sK`/`sV` `cp.async` and skips the inner `m_block` loop containing the only `cp.async.wait_all`
before epilogue `sdK`/`sdV` shared-memory accesses. -/
def SafePosSeqlenQ (L : Launch ℝ) (_M₀ : Mem ℝ) (_sz : (memSpec (𝕜 := ℝ)).Sizes) : Prop :=
  ∃ zLq : ℤ, MemRead.load L.param 180 .w32 = some (.int zLq) ∧ 1 ≤ toSigned .w32 zLq

private theorem sync_checked : summary.sync.checkBarSyncCpAsync = true := by decide

/-- CTA synchronization acyclicity & deadlock-freedom on `summary.sync`. -/
theorem cta_sync_deadlock_free :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding SafePosSeqlenQ :=
  summary.sync.allCtasDeadlockFree_of_barSyncCpAsync sync_checked (memSpec (𝕜 := ℝ)) params binding SafePosSeqlenQ

private theorem cta_sync_deadlock_free_uncond :
    summary.sync.AllCtasDeadlockFree (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True) :=
  summary.sync.allCtasDeadlockFree_of_barSyncCpAsync sync_checked (memSpec (𝕜 := ℝ)) params binding (fun _ _ _ => True)

private noncomputable def nestedSkel0 : List NestedSkelItem :=
  (extractNestedSkel summary.sync.ntid (summary.sync.groups[0]?.map (·.items) |>.getD [])).getD []
private noncomputable def tr0Val : SymTerm := DrfSummary.mkGridStrideTrips 184 6
private noncomputable def gLeadVal : SymTerm :=
  match nestedSkel0[0]? with
  | some (NestedSkelItem.loop _ _ _ _ bs _) => match bs[0]? with | some (NestedSkelItem.bar _ g) => g | _ => .const 0
  | _ => .const 0
private noncomputable def gBodyVal : SymTerm :=
  match gLeadVal with | .app2 (.pbin .and) gb _ => gb | _ => .const 1
private noncomputable def baseVal : SymTerm :=
  match nestedSkel0[0]? with
  | some (NestedSkelItem.loop _ _ _ _ bs _) => match bs[2]? with
    | some (NestedSkelItem.loop _ _ _ tr1 _ _) => (matchInnerTripsBase tr1).getD (.const 0)
    | _ => .const 0
  | _ => .const 0
private noncomputable def lg1Val : SymTerm :=
  match nestedSkel0[0]? with
  | some (NestedSkelItem.loop _ _ _ _ bs _) => match bs[2]? with
    | some (NestedSkelItem.loop _ _ lg1 _ _ _) => lg1
    | _ => .const 1
  | _ => .const 1
private noncomputable def nestedCfg : NestedLoopCfg := { outerIdx := 0, leadBarIdx := 0, innerSubIdx := 2, gBody := gBodyVal, allowNotEq0 := true, impLg1FromBody := true, lg1 := lg1Val }

private theorem outer_lead_checked : checkOuterLeadIsGridStride 632 184 6 nestedCfg.gBody tr0Val gLeadVal = true := by decide

private theorem outer_lead_valid :
    OuterLeadOrderValid summary (memSpec (𝕜 := ℝ)) params binding SafePosSeqlenQ nestedCfg.gBody tr0Val gLeadVal := by
  apply outerLeadOrderValid_of_gridStride outer_lead_checked
  intro L M₀ sz s inp _ hL hM hSpec hpre
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec, LoweredSpec.of, Spec.Lowering.lower] at sz hpre
  obtain ⟨_, hlay_holds⟩ := hpre
  simp only [List.forall_mem_cons] at hlay_holds
  have hLk_in := hlay_holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGrid_in := hlay_holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
    Spec.HasShape.shape_scalar, Spec.HasShape.shape_dim] at hLk_in hGrid_in
  rw [Spec.Lowering.Tolerance.holds_none] at hLk_in hGrid_in
  have hLk0 := hLk_in ⟨⟩
  have hGx := hGrid_in ⟨⟨0, by decide⟩, ⟨⟩⟩
  dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.HasSpecEntryType.specEntryType,
    SpecEntryType.type, SpecEntryType.lower, cast_eq, ↓reduceDIte,
    Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same] at hLk0 hGx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hLk0 hGx
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hLk0 hGx
  cases hlk : MemRead.intAt? L.param 184 .w32 with
  | none => rw [hlk] at hLk0; simp at hLk0
  | some zLk =>
    obtain ⟨hlk_ld, hlk_rng⟩ := load_of_intAt?_fits hL.2.2.2.2.2 hlk
    rw [hlk] at hLk0 hGx
    simp only [Option.map_some, Option.some.injEq, SrcValue.int.injEq] at hLk0
    rw [PtxSem.Symbolic.Reconstruct.SummaryTactic.signedBits_eq_toSigned] at hLk0
    have hlk_eq : toSigned .w32 zLk = (sz.Lk : ℤ) := by
      rcases hLk0 with h | ⟨_, hne, _⟩
      · exact h
      · cases hne
    have hlk_nn : 0 ≤ toSigned .w32 zLk := by omega
    have hlk_lt : toSigned .w32 zLk < 2147483648 := by
      unfold toSigned at hlk_eq ⊢; simp only [Width.bits] at hlk_eq hlk_rng ⊢; split_ifs at hlk_eq ⊢ <;> omega
    cases hdet : MemRead.intAt? L.param 632 .w8 with
    | none =>
      right
      rw [hdet] at hGx
      simp only [Option.map_none, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq] at hGx
      rw [PtxSem.Symbolic.Reconstruct.SummaryTactic.signedBits_eq_toSigned] at hGx
      have hnx : (L.nctaid.x : ℤ) = (toSigned .w32 zLk + 64 - 1).tdiv 64 := by
        rcases hGx with h | ⟨_, hne, _⟩
        · by_contra hne; simp [hne] at h
        · cases hne
      have htdiv : (toSigned .w32 zLk + 64 - 1).tdiv 64 = (toSigned .w32 zLk + (64 - 1)) / 64 := by
        rw [show toSigned .w32 zLk + 64 - 1 = toSigned .w32 zLk + (64 - 1) by ring]
        exact Int.tdiv_eq_ediv_of_nonneg (by omega)
      refine ⟨zLk, hlk_ld, hlk_nn, hlk_lt, ?_⟩
      change (L.nctaid.x : ℤ) = (toSigned .w32 zLk + (64 - 1)) / 64
      rw [← htdiv]; exact hnx
    | some zDet =>
      obtain ⟨hdet_ld, hdet_rng⟩ := load_of_intAt?_fits hL.2.2.2.2.2 hdet
      by_cases hdz : zDet = 0
      · right
        subst hdz
        rw [hdet] at hGx
        simp only [Option.map_some, Option.bind_some, ↓reduceIte, not_true_eq_false,
          Option.some.injEq, SrcValue.int.injEq] at hGx
        rw [PtxSem.Symbolic.Reconstruct.SummaryTactic.signedBits_eq_toSigned] at hGx
        have hnx : (L.nctaid.x : ℤ) = (toSigned .w32 zLk + 64 - 1).tdiv 64 := by
          rcases hGx with h | ⟨_, hne, _⟩
          · by_contra hne; simp [hne] at h
          · cases hne
        have htdiv : (toSigned .w32 zLk + 64 - 1).tdiv 64 = (toSigned .w32 zLk + (64 - 1)) / 64 := by
          rw [show toSigned .w32 zLk + 64 - 1 = toSigned .w32 zLk + (64 - 1) by ring]
          exact Int.tdiv_eq_ediv_of_nonneg (by omega)
        refine ⟨zLk, hlk_ld, hlk_nn, hlk_lt, ?_⟩
        change (L.nctaid.x : ℤ) = (toSigned .w32 zLk + (64 - 1)) / 64
        rw [← htdiv]; exact hnx
      · left
        refine ⟨zDet, hdet_ld, ?_⟩
        simp only [Width.bits, show (2 ^ 8 : ℤ) = 256 by norm_num] at hdet_rng
        rw [Int.emod_eq_of_lt hdet_rng.1 hdet_rng.2]; exact hdz

private theorem inner_base_checked : matchCdivPow2Sub1 6 baseVal = some (.var (.param 180 .w32)) := rfl
private theorem inner_base_valid :
    InnerBaseIntValid summary (memSpec (𝕜 := ℝ)) params binding SafePosSeqlenQ nestedCfg.gBody baseVal true := by
  apply innerBaseIntValid_of_posParamCdivSub1 inner_base_checked
  intro L M₀ sz s inp hSafe hL hM hSpec hpre
  obtain ⟨zLq, hlq_ld, hlq_ge1⟩ := hSafe
  refine ⟨zLq, hlq_ld, hlq_ge1, ?_⟩
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec, LoweredSpec.of, Spec.Lowering.lower] at sz hpre
  obtain ⟨_, hlay_holds⟩ := hpre
  simp only [List.forall_mem_cons] at hlay_holds
  have hRnd_in := hlay_holds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
    Spec.HasShape.shape_scalar, Spec.HasShape.shape_dim] at hRnd_in
  rw [Spec.Lowering.Tolerance.holds_none] at hRnd_in
  have hRnd0 := hRnd_in ⟨⟩
  dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.HasSpecEntryType.specEntryType,
    SpecEntryType.type, SpecEntryType.lower, cast_eq, ↓reduceDIte,
    Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same] at hRnd0
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hRnd0
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hRnd0
  have hlq_int : MemRead.intAt? L.param 180 .w32 = some zLq := by simp [MemRead.intAt?, hlq_ld]
  rw [hlq_int] at hRnd0
  cases hrnd : MemRead.intAt? L.param 196 .w32 with
  | none =>
    have hbn : ∀ {α β : Type} (o : Option α), o.bind (fun _ => (none : Option β)) = none := fun o => by cases o <;> rfl
    rw [hrnd] at hRnd0
    simp only [Option.map_none, Option.bind_none, hbn, reduceCtorEq, false_and, exists_false, or_self] at hRnd0
  | some zRnd =>
    obtain ⟨_, hrnd_rng⟩ := load_of_intAt?_fits hL.2.2.2.2.2 hrnd
    rw [hrnd] at hRnd0
    simp only [Option.map_some, Option.bind_some, SrcValue.Same, Option.some.injEq, SrcValue.int.injEq] at hRnd0
    rw [PtxSem.Symbolic.Reconstruct.SummaryTactic.signedBits_eq_toSigned,
        PtxSem.Symbolic.Reconstruct.SummaryTactic.signedBits_eq_toSigned] at hRnd0
    have heq : toSigned .w32 zRnd = (toSigned .w32 zLq + 127).tdiv 128 * 128 := by
      rcases hRnd0 with h | ⟨_, hne, _⟩
      · by_contra hne; simp [hne] at h
      · cases hne
    have hrnd_lt : toSigned .w32 zRnd < 2147483648 := by
      unfold toSigned; simp only [Width.bits] at hrnd_rng ⊢; split_ifs <;> omega
    have htdiv : (toSigned .w32 zLq + 127).tdiv 128 = (toSigned .w32 zLq + 127) / 128 :=
      Int.tdiv_eq_ediv_of_nonneg (by omega)
    rw [htdiv] at heq; omega

private theorem inner_guard_checked : checkInnerGuardIsAndPosParam 180 nestedCfg.gBody nestedCfg.lg1 = true := by decide
private theorem inner_guard_valid :
    InnerGuardValid summary (memSpec (𝕜 := ℝ)) params binding SafePosSeqlenQ nestedCfg :=
  innerGuardValid_of_and_posParam inner_guard_checked (fun _ _ _ _ _ hSafe _ _ _ _ => hSafe)

private noncomputable def nestedAccsTable : List NestedAccData := [
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(1,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [(0,true)], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := true, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := true, afterLead := true, befOuterBars := [], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [(0,true)], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(1,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [(2,true)], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := true, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [(0,true)], aftInnerBars := [(0,true), (1,true), (2,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(3,true)], aftOuterBars := [(1,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true), (1,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := true, impLg0 := false, impLg1 := true, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [(0,true)] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := true, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [(4,true)], aftOuterBars := [(1,true), (3,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(1,true), (3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(1,true), (3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(1,true), (3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] },
  { isInner := false, impLg0 := false, impLg1 := false, impBody := true, notLast1 := false, afterLead := true, befOuterBars := [], aftOuterBars := [(1,true), (3,true), (4,true)], befInnerLoop := false, aftInnerLoop := false, cp0InnerBars := [], befInnerBars := [], cp1InnerBars := [], aftInnerBars := [] }
]
private noncomputable def ivDag : SymDag := #[
  SymDagNode.var (PtxSem.Symbolic.Var.tid),
  SymDagNode.const 3,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 0 1,
  SymDagNode.const 504,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 2 3,
  SymDagNode.const 56,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 0 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 4 6,
  SymDagNode.const 7680,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 2 8,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 7 9,
  SymDagNode.const 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 0 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 12 11,
  SymDagNode.const 31,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 0 14,
  SymDagNode.const 2,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 15 16,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 13 17,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 18 11,
  SymDagNode.const 512,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 19 20,
  SymDagNode.const 4,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 18 22,
  SymDagNode.const 14336,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 23 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 21 25,
  SymDagNode.const 6,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 18 27,
  SymDagNode.const 448,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 28 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 18 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 31 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 30 32,
  SymDagNode.const 8,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 18 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 33 35,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 26 36,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 0 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 13 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 39 17,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 41 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 43 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 42 44,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 46 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 48 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 47 49,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 50 51,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 45 52,
  SymDagNode.const 16,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 13 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 55 17,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 56 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 57 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 56 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 59 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 58 60,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 56 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 62 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 56 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 64 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 63 65,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 56 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 66 67,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 61 68,
  SymDagNode.const 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 13 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 71 17,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 72 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 73 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 72 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 75 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 74 76,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 72 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 78 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 72 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 80 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 79 81,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 72 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 82 83,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 77 84,
  SymDagNode.const 65536,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 37 37,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 87,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 18 16,
  SymDagNode.const 0,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 89 90,
  SymDagNode.const 4294967280,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 91 54 92,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 93 93,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 53 53,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 96,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 16,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 98 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 99 54 92,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 100 100,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 69 69,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 103,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 56 16,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 105 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 106 54 92,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 107 107,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 85 85,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 110,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 72 16,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 112 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 113 54 92,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 114 114,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 115,
  SymDagNode.const 2048,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 118 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 120 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 122 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 124 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 18 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 126 90,
  SymDagNode.const 32,
  SymDagNode.const 4294967264,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 127 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 130 130,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 40 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 133 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 134 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 135 135,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 56 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 138 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 139 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 140 140,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 72 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 143 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 144 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 145 145,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 118 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 120 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 122 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 124 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 131 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 136 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 154,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 141 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 156,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 146 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 158,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 118 152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 120 154,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 122 156,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 124 158,
  SymDagNode.const 8192,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 164,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 165 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 164,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 167 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 164,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 169 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 164,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 171 115,
  SymDagNode.const 10240,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 173,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 174 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 173,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 176 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 173,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 178 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 173,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 180 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 165 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 167 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 169 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 171 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 174 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 176 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 178 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 180 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 165 152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 167 154,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 169 156,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 171 158,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 174 152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 176 154,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 178 156,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 180 158,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 28 20,
  SymDagNode.const 3072,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 19 199,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 198 200,
  SymDagNode.const 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 18 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 203 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 33 204,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 201 205,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 46 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 41 199,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 207 208,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 40 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 210 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 50 211,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 209 212,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 62 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 57 199,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 214 215,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 56 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 217 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 66 218,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 216 219,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 78 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 73 199,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 221 222,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 72 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 224 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 82 225,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 223 226,
  SymDagNode.const 4294950912,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 228,
  SymDagNode.const 4294952960,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 233,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 233,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 233,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 233,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 206 206,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 238 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 213 213,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 240 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 220 220,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 242 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 227 227,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 244 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 94 88,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 246 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 101 97,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 248 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 108 104,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 250 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 115 111,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 252 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 238 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 240 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 242 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 244 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 131 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 258,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 136 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 260,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 141 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 262,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 146 228,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 264,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 234 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 235 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 236 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 237 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 254 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 255 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 256 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 257 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 229 152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 230 154,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 231 156,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 232 158,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 246 258,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 248 260,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 250 262,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 252 264,
  SymDagNode.const 4294959104,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 282,
  SymDagNode.const 4294961152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 88 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 97 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 104 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 111 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 283 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 284 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 285 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 286 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 0 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 296 199,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 0 0,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 298 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 297 299,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 298 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 0 16,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 302 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 301 303,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 0 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 305 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 304 306,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 300 307,
  SymDagNode.const 73728,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 308 308,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 310,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 0 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 312 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 313 54 92,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 311 314,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 0 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 316 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 317 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 311 318,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 319 314,
  SymDagNode.const 32768,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 238 321,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 322 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 240 321,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 324 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 242 321,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 326 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 244 321,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 328 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 322 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 324 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 326 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 328 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 130 93,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 334 334,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 322 335,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 135 100,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 337 337,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 324 338,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 140 107,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 340 340,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 326 341,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 145 114,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 343 343,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 328 344,
  SymDagNode.const 40960,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 238 346,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 347 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 240 346,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 349 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 242 346,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 351 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 244 346,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 353 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 347 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 349 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 351 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 353 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 347 335,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 349 338,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 351 341,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 353 344,
  SymDagNode.const (-8192),
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 311 363,
  SymDagNode.const (-7168),
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 311 365,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 315 363,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 315 365,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 319 363,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 319 365,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 319 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 371 314,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 38 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 13 373,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 374 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 375 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 374 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 376 377,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 374 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 379 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 374 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 381 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 380 382,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 378 383,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 374 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 385 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 384 386,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 373 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 13 388,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 389 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 390 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 389 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 391 392,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 389 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 394 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 389 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 396 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 395 397,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 393 398,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 389 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 400 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 399 401,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 39 373,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 403 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 404 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 403 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 405 406,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 403 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 408 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 403 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 410 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 409 411,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 407 412,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 403 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 414 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 413 415,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 39 388,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 417 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 418 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 417 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 419 420,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 417 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 422 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 417 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 424 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 423 425,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 421 426,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 417 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 428 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 427 429,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 55 373,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 431 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 432 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 431 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 433 434,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 431 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 436 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 431 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 438 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 437 439,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 435 440,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 431 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 442 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 441 443,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 55 388,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 445 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 446 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 445 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 447 448,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 445 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 450 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 445 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 452 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 451 453,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 449 454,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 445 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 456 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 455 457,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 71 373,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 459 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 460 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 459 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 461 462,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 459 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 464 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 459 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 466 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 465 467,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 463 468,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 459 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 470 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 469 471,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 71 388,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 473 202,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 474 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 473 34,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 475 476,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 473 27,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 478 29,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 473 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 480 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 479 481,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 477 482,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 473 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 484 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 483 485,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 387 387,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 487,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 374 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 489 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 490 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 491 491,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 492,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 402 402,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 494,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 389 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 496 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 497 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 498 498,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 499,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 416 416,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 501,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 403 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 503 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 504 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 505 505,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 506,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 430 430,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 508,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 417 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 510 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 511 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 512 512,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 513,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 444 444,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 515,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 431 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 517 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 518 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 519 519,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 520,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 458 458,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 522,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 445 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 524 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 525 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 526 526,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 527,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 472 472,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 529,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 459 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 531 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 532 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 533 533,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 534,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 486 486,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 309 536,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 473 22,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 538 90,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 539 128 129,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 540 540,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 541,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 374 374,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 543 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 374 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 545 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 544 546,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 547 380,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 548 382,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 379 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 549 550,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 389 389,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 552 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 389 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 554 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 553 555,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 556 395,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 557 397,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 394 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 558 559,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 403 403,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 561 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 403 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 563 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 562 564,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 565 409,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 566 411,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 408 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 567 568,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 417 417,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 570 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 417 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 572 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 571 573,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 574 423,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 575 425,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 422 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 576 577,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 431 431,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 579 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 431 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 581 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 580 582,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 583 437,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 584 439,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 436 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 585 586,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 445 445,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 588 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 445 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 590 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 589 591,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 592 451,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 593 453,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 450 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 594 595,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 459 459,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 597 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 459 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 599 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 598 600,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 601 465,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 602 467,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 464 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 603 604,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 473 473,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 606 128,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 473 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 608 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 607 609,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 610 479,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 611 481,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 478 20,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 612 613,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 615 492,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 617 499,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 619 506,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 621 513,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 623 520,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 625 527,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 627 534,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 117,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 629 541,
  SymDagNode.const 4096,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 632 492,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 634 499,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 636 506,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 638 513,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 640 520,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 642 527,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 644 534,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 646 541,
  SymDagNode.const 6144,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 649 492,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 651 499,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 653 506,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 655 513,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 657 520,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 659 527,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 661 534,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 648,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 663 541,
  SymDagNode.const 1024,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 19 665,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 198 666,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 667 205,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 41 665,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 207 669,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 670 212,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 57 665,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 214 672,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 673 219,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 73 665,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 221 675,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 676 226,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 668 668,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 678,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 679 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 671 671,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 681,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 682 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 674 674,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 684,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 685 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 677 677,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 687,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 688 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 679 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 690 94,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 682 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 692 101,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 685 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 694 108,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 688 631,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 696 115,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 679 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 682 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 685 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 688 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 690 131,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 692 136,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 694 141,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 696 146,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 679 152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 682 154,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 685 156,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 688 158,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 690 152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 692 154,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 694 156,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 696 158,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 492 488,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 722 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 499 495,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 724 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 506 502,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 726 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 513 509,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 728 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 520 516,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 730 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 527 523,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 732 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 534 530,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 734 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 541 537,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 736 282,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 287,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 287,
  SymDagNode.const 4294963200,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 746,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 746,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 746,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 746,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 746,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 746,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 746,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 746,
  SymDagNode.const 4294965248,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 488 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 495 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 502 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 509 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 516 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 523 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 530 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 537 755,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 296 665,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 764 299,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 0 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 766 70,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 306 767,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 768 301,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 765 769,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 770 770,
  SymDagNode.const 49152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 771 772,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 0 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 774 90,
  SymDagNode.const 64,
  SymDagNode.const 4294967232,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 775 776 777,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 773 778
]
private noncomputable def ivDagEntriesTable : List (Nat × Nat × Nat) := [(10,0,2040), (37,0,2552), (38,0,3), (53,8,2544), (69,512,3064), (85,520,3056), (95,65568,70608), (102,65584,70592), (109,66592,71632), (116,66608,71616), (119,67616,72656), (121,67632,72640), (123,68640,73680), (125,68656,73664), (132,65600,70576), (137,65616,70560), (142,66624,71600), (147,66640,71584), (148,67648,72624), (149,67664,72608), (150,68672,73648), (151,68688,73632), (153,65632,70544), (155,65648,70528), (157,66656,71568), (159,66672,71552), (160,67680,72592), (161,67696,72576), (162,68704,73616), (163,68720,73600), (166,73760,78800), (168,73776,78784), (170,74784,79824), (172,74800,79808), (175,75808,80848), (177,75824,80832), (179,76832,81872), (181,76848,81856), (182,73792,78768), (183,73808,78752), (184,74816,79792), (185,74832,79776), (186,75840,80816), (187,75856,80800), (188,76864,81840), (189,76880,81824), (190,73824,78736), (191,73840,78720), (192,74848,79760), (193,74864,79744), (194,75872,80784), (195,75888,80768), (196,76896,81808), (197,76912,81792), (206,0,3576), (213,512,4088), (220,8,3568), (227,520,4080), (229,49152,54256), (230,49168,54240), (231,50176,55280), (232,50192,55264), (234,51200,56304), (235,51216,56288), (236,52224,57328), (237,52240,57312), (239,32,7120), (241,1056,8144), (243,48,7104), (245,1072,8128), (247,49184,54224), (249,49200,54208), (251,50208,55248), (253,50224,55232), (254,64,7088), (255,1088,8112), (256,80,7072), (257,1104,8096), (259,49216,54192), (261,49232,54176), (263,50240,55216), (265,50256,55200), (266,51264,56240), (267,51280,56224), (268,52288,57264), (269,52304,57248), (270,96,7056), (271,1120,8080), (272,112,7040), (273,1136,8064), (274,49248,54160), (275,49264,54144), (276,50272,55184), (277,50288,55168), (278,49248,54160), (279,49264,54144), (280,50272,55184), (281,50288,55168), (283,57344,62448), (284,57360,62432), (285,58368,63472), (286,58384,63456), (288,59392,64496), (289,59408,64480), (290,60416,65520), (291,60432,65504), (292,57408,62384), (293,57424,62368), (294,58432,63408), (295,58448,63392), (308,0,3582), (315,73744,80876), (319,73760,80860), (320,73776,80844), (323,32800,39888), (325,33824,40912), (327,32816,39872), (329,33840,40896), (330,32832,39856), (331,33856,40880), (332,32848,39840), (333,33872,40864), (336,32864,39824), (339,33888,40848), (342,32880,39808), (345,33904,40832), (348,40992,48080), (350,42016,49104), (352,41008,48064), (354,42032,49088), (355,41024,48048), (356,42048,49072), (357,41040,48032), (358,42064,49056), (359,41056,48016), (360,42080,49040), (361,41072,48000), (362,42096,49024), (364,65536,72700), (366,66560,73724), (367,65552,72684), (368,66576,73708), (369,65568,72668), (370,66592,73692), (372,65584,72652), (387,0,432), (17,0,7), (402,72,504), (416,8,440), (430,64,496), (444,512,944), (458,584,1016), (472,520,952), (486,576,1008), (493,73792,74528), (500,73936,74672), (507,73808,74544), (514,73920,74656), (521,74816,75552), (528,74960,75696), (535,74832,75568), (542,74944,75680), (551,0,440), (560,64,504), (569,512,952), (578,576,1016), (587,32,408), (596,96,472), (605,544,920), (614,608,984), (616,75840,76576), (618,75984,76720), (620,75856,76592), (622,75968,76704), (624,76864,77600), (626,77008,77744), (628,76880,77616), (630,76992,77728), (633,77888,78624), (635,78032,78768), (637,77904,78640), (639,78016,78752), (641,78912,79648), (643,79056,79792), (645,78928,79664), (647,79040,79776), (650,79936,80672), (652,80080,80816), (654,79952,80688), (656,80064,80800), (658,80960,81696), (660,81104,81840), (662,80976,81712), (664,81088,81824), (668,0,1528), (671,512,2040), (674,8,1520), (677,520,2032), (680,65568,68560), (683,66592,69584), (686,65584,68544), (689,66608,69568), (691,69664,72656), (693,70688,73680), (695,69680,72640), (697,70704,73664), (698,65600,68528), (699,66624,69552), (700,65616,68512), (701,66640,69536), (702,69696,72624), (703,70720,73648), (704,69712,72608), (705,70736,73632), (706,65632,68496), (707,66656,69520), (708,65648,68480), (709,66672,69504), (710,69728,72592), (711,70752,73616), (712,69744,72576), (713,70768,73600), (714,65536,66400), (715,65680,66544), (716,65552,66416), (717,65664,66528), (718,66560,67424), (719,66704,67568), (720,66576,67440), (721,66688,67552), (723,65600,66336), (725,65744,66480), (727,65616,66352), (729,65728,66464), (731,66624,67360), (733,66768,67504), (735,66640,67376), (737,66752,67488), (738,67584,68448), (739,67728,68592), (740,67600,68464), (741,67712,68576), (742,68608,69472), (743,68752,69616), (744,68624,69488), (745,68736,69600), (747,69632,70496), (748,69776,70640), (749,69648,70512), (750,69760,70624), (751,70656,71520), (752,70800,71664), (753,70672,71536), (754,70784,71648), (756,71680,72544), (757,71824,72688), (758,71696,72560), (759,71808,72672), (760,72704,73568), (761,72848,73712), (762,72720,73584), (763,72832,73696), (770,0,1534), (779,49216,52156)]
private noncomputable def ivGuidesTable : List (Option IvGuide) := [some (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.add32 (.add32 (.dag 10) (.dag 10)) (.const))))), some (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.selp (.const) (.const))) (.selp (.add32 (.add32 (.add32 (.dag 10) (.dag 10)) (.selp (.const) (.const))) (.const)) (.selp (.add32 (.add32 (.add32 (.dag 10) (.dag 10)) (.selp (.const) (.const))) (.const)) (.selp (.add32 (.add32 (.add32 (.dag 10) (.dag 10)) (.selp (.const) (.const))) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.add32 (.add32 (.dag 10) (.dag 10)) (.const))))))))))))), some (.selp (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 95) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 95) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 102) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 102) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 109) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 109) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 116) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 116) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 119) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 119) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 121) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 121) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 123) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 123) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 125) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 125) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 132) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 132) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 137) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 137) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 142) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 142) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 147) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 147) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 148) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 148) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 149) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 149) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 150) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 150) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 151) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 151) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 153) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 153) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 155) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 155) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 157) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 157) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 159) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 159) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 160) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 160) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 161) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 161) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 162) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 162) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 163) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 163) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 37) (.dag 37))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 53) (.dag 53))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 69) (.dag 69))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 85) (.dag 85))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 166) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 166) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 168) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 168) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 170) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 170) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 172) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 172) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 175) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 175) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 177) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 177) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 179) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 179) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 181) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 181) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 182) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 182) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 183) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 183) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 184) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 184) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 185) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 185) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 186) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 186) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 187) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 187) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 188) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 188) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 189) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 189) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 190) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 190) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 191) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 191) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 192) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 192) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 193) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 193) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 194) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 194) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 195) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 195) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 196) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 196) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 197) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 197) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 206) (.dag 206)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 206) (.dag 206)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 213) (.dag 213)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 213) (.dag 213)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 220) (.dag 220)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 220) (.dag 220)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 227) (.dag 227)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 227) (.dag 227)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 229) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 229) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 230) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 230) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 231) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 231) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 232) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 232) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 234) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 234) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 235) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 235) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 236) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 236) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 237) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 237) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 239) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 239) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 241) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 241) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 243) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 243) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 245) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.dag 245) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 247) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 247) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 249) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 249) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 251) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 251) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 253) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 253) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 254) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 254) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 255) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 255) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 256) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 256) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 257) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.dag 257) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 259) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 259) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 261) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 261) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 263) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 263) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 265) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 265) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 266) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 266) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 267) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 267) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 268) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 268) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 269) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 269) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 270) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 270) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 271) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 271) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 272) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 272) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.dag 273) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.dag 273) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 274) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 274) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 275) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 275) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 276) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 276) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 277) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 277) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 278) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 278) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 279) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 279) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 280) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 280) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 281) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 281) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 283) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 283) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 284) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 284) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 285) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 285) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 286) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 286) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 288) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 288) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 289) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 289) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 290) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 290) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 291) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 291) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 239) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 239) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 241) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 241) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 243) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 243) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 245) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 245) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 254) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 254) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 255) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 255) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 256) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 256) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 257) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 257) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 292) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 292) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 293) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 293) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 294) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 294) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 295) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 295) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 259) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 259) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 261) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 261) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 263) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 263) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 265) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 265) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 270) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 270) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 271) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 271) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 272) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 272) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 273) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 273) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.add32 (.dag 274) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 274) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 275) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 275) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 276) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 276) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 277) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 277) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 278) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 278) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 279) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 279) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 280) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 280) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 281) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.dag 281) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.add32 (.const) (.add32 (.dag 308) (.dag 308))), some (.add32 (.add32 (.const) (.add32 (.dag 308) (.dag 308))) (.const)), some (.dag 315), some (.add32 (.dag 315) (.const)), some (.dag 319), some (.add32 (.dag 319) (.const)), some (.dag 320), some (.add32 (.dag 320) (.const)), some (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 323) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 323) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 325) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 325) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 327) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 327) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 329) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 329) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 330) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 330) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 331) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 331) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 332) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 332) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 333) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 333) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 336) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 336) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 339) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 339) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 342) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 342) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 345) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 345) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 348) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 348) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 350) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 350) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 352) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 352) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 354) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 354) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 355) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 355) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 356) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 356) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 357) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 357) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 358) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 358) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 359) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 359) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 360) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 360) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 361) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 361) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 362) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 362) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), none, some (.dag 364), some (.dag 366), some (.dag 367), some (.dag 368), some (.dag 369), some (.dag 370), some (.dag 372), some (.add32 (.dag 372) (.const)), some (.selp (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.shl32 (.dag 17))) (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 493) (.shl32 (.dag 17))) (.selp (.add32 (.dag 500) (.shl32 (.dag 17))) (.selp (.add32 (.dag 507) (.shl32 (.dag 17))) (.selp (.add32 (.dag 514) (.shl32 (.dag 17))) (.selp (.add32 (.dag 521) (.shl32 (.dag 17))) (.selp (.add32 (.dag 528) (.shl32 (.dag 17))) (.selp (.add32 (.dag 535) (.shl32 (.dag 17))) (.add32 (.dag 542) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 616) (.shl32 (.dag 17))) (.selp (.add32 (.dag 618) (.shl32 (.dag 17))) (.selp (.add32 (.dag 620) (.shl32 (.dag 17))) (.selp (.add32 (.dag 622) (.shl32 (.dag 17))) (.selp (.add32 (.dag 624) (.shl32 (.dag 17))) (.selp (.add32 (.dag 626) (.shl32 (.dag 17))) (.selp (.add32 (.dag 628) (.shl32 (.dag 17))) (.add32 (.dag 630) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 633) (.shl32 (.dag 17))) (.selp (.add32 (.dag 635) (.shl32 (.dag 17))) (.selp (.add32 (.dag 637) (.shl32 (.dag 17))) (.selp (.add32 (.dag 639) (.shl32 (.dag 17))) (.selp (.add32 (.dag 641) (.shl32 (.dag 17))) (.selp (.add32 (.dag 643) (.shl32 (.dag 17))) (.selp (.add32 (.dag 645) (.shl32 (.dag 17))) (.add32 (.dag 647) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 650) (.shl32 (.dag 17))) (.selp (.add32 (.dag 652) (.shl32 (.dag 17))) (.selp (.add32 (.dag 654) (.shl32 (.dag 17))) (.selp (.add32 (.dag 656) (.shl32 (.dag 17))) (.selp (.add32 (.dag 658) (.shl32 (.dag 17))) (.selp (.add32 (.dag 660) (.shl32 (.dag 17))) (.selp (.add32 (.dag 662) (.shl32 (.dag 17))) (.add32 (.dag 664) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.add32 (.add32 (.dag 10) (.dag 10)) (.const))))), some (.selp (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 680) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 680) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 683) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 683) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 686) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 686) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 689) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 689) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 691) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 691) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 693) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 693) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 695) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 695) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 697) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 697) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 698) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 698) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 699) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 699) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 700) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 700) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 701) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 701) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 702) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 702) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 703) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 703) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 704) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 704) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 705) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 705) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 706) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 706) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 707) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 707) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 708) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 708) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 709) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 709) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 710) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 710) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 711) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 711) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 712) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 712) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 713) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 713) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 714) (.shl32 (.dag 17))) (.selp (.add32 (.dag 715) (.shl32 (.dag 17))) (.selp (.add32 (.dag 716) (.shl32 (.dag 17))) (.selp (.add32 (.dag 717) (.shl32 (.dag 17))) (.selp (.add32 (.dag 718) (.shl32 (.dag 17))) (.selp (.add32 (.dag 719) (.shl32 (.dag 17))) (.selp (.add32 (.dag 720) (.shl32 (.dag 17))) (.add32 (.dag 721) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 723) (.shl32 (.dag 17))) (.selp (.add32 (.dag 725) (.shl32 (.dag 17))) (.selp (.add32 (.dag 727) (.shl32 (.dag 17))) (.selp (.add32 (.dag 729) (.shl32 (.dag 17))) (.selp (.add32 (.dag 731) (.shl32 (.dag 17))) (.selp (.add32 (.dag 733) (.shl32 (.dag 17))) (.selp (.add32 (.dag 735) (.shl32 (.dag 17))) (.add32 (.dag 737) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 551) (.dag 551)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 560) (.dag 560)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 569) (.dag 569)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 578) (.dag 578)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 587) (.dag 587)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 596) (.dag 596)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 605) (.dag 605)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.dag 614) (.dag 614)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32 (.dag 738) (.shl32 (.dag 17))) (.selp (.add32 (.dag 739) (.shl32 (.dag 17))) (.selp (.add32 (.dag 740) (.shl32 (.dag 17))) (.selp (.add32 (.dag 741) (.shl32 (.dag 17))) (.selp (.add32 (.dag 742) (.shl32 (.dag 17))) (.selp (.add32 (.dag 743) (.shl32 (.dag 17))) (.selp (.add32 (.dag 744) (.shl32 (.dag 17))) (.add32 (.dag 745) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 723) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 725) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 727) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 729) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 731) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 733) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 735) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.dag 737) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32 (.dag 747) (.shl32 (.dag 17))) (.selp (.add32 (.dag 748) (.shl32 (.dag 17))) (.selp (.add32 (.dag 749) (.shl32 (.dag 17))) (.selp (.add32 (.dag 750) (.shl32 (.dag 17))) (.selp (.add32 (.dag 751) (.shl32 (.dag 17))) (.selp (.add32 (.dag 752) (.shl32 (.dag 17))) (.selp (.add32 (.dag 753) (.shl32 (.dag 17))) (.add32 (.dag 754) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 723) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 725) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 727) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 729) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 731) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 733) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 735) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.dag 737) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32 (.dag 756) (.shl32 (.dag 17))) (.selp (.add32 (.dag 757) (.shl32 (.dag 17))) (.selp (.add32 (.dag 758) (.shl32 (.dag 17))) (.selp (.add32 (.dag 759) (.shl32 (.dag 17))) (.selp (.add32 (.dag 760) (.shl32 (.dag 17))) (.selp (.add32 (.dag 761) (.shl32 (.dag 17))) (.selp (.add32 (.dag 762) (.shl32 (.dag 17))) (.add32 (.dag 763) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 723) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 725) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 727) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 729) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 731) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 733) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 735) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.dag 737) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitSelpConst 0 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.add32 (.add32 (.dag 770) (.dag 770)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.dag 779), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.add32 (.add32 (.dag 770) (.dag 770)) (.const)) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.dag 779) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const)), some (.add32 (.add32 (.dag 10) (.dag 10)) (.const))]
private noncomputable def ivTable : List (Option (ℤ × ℤ)) := [
  some (65536, 81904), some (0, 65520), some (65536, 71678), some (67584, 73726),
  some (65568, 71646), some (67616, 73694), some (65600, 71614), some (67648, 73662),
  some (65632, 71582), some (67680, 73630), some (73728, 79870), some (75776, 81918),
  some (73760, 79838), some (75808, 81886), some (73792, 79806), some (75840, 81854),
  some (73824, 79774), some (75872, 81822), some (0, 24574), some (49152, 55294),
  some (51200, 57342), some (32, 24542), some (49184, 55262), some (51232, 57310),
  some (64, 24510), some (49216, 55230), some (51264, 57278), some (96, 24478),
  some (49248, 55198), some (51296, 57246), some (8192, 32766), some (57344, 63486),
  some (59392, 65534), some (8224, 32734), some (57376, 63454), some (59424, 65502),
  some (8256, 32702), some (57408, 63422), some (59456, 65470), some (8288, 32670),
  some (57440, 63390), some (59488, 65438), some (73728, 80892), some (74752, 81916),
  some (73744, 80876), some (74768, 81900), some (73760, 80860), some (74784, 81884),
  some (73776, 80844), some (74800, 81868), some (32768, 40958), some (32800, 40926),
  some (32832, 40894), some (32864, 40862), some (40960, 49150), some (40992, 49118),
  some (41024, 49086), some (41056, 49054), none, some (65536, 72700),
  some (66560, 73724), some (65552, 72684), some (66576, 73708), some (65568, 72668),
  some (66592, 73692), some (65584, 72652), some (66608, 73676), some (73728, 75774),
  some (73792, 75710), some (32768, 34814), some (40960, 43006), some (75776, 77822),
  some (75840, 77758), some (34816, 36862), some (43008, 45054), some (77824, 79870),
  some (77888, 79806), some (36864, 38910), some (45056, 47102), some (79872, 81918),
  some (79936, 81854), some (38912, 40958), some (47104, 49150), some (32768, 49136),
  some (65536, 69630), some (69632, 73726), some (49152, 51198), some (57344, 59390),
  some (65568, 69598), some (69664, 73694), some (51200, 53246), some (59392, 61438),
  some (65600, 69566), some (69696, 73662), some (53248, 55294), some (61440, 63486),
  some (65632, 69534), some (69728, 73630), some (55296, 57342), some (63488, 65534),
  some (65536, 67582), some (65600, 67518), some (0, 18430), some (8192, 26622),
  some (67584, 69630), some (67648, 69566), some (2048, 20478), some (10240, 28670),
  some (69632, 71678), some (69696, 71614), some (4096, 22526), some (12288, 30718),
  some (71680, 73726), some (71744, 73662), some (6144, 24574), some (14336, 32766),
  some (49152, 52220), some (50176, 53244), some (49216, 52156), some (50240, 53180),
  some (53248, 56316), some (54272, 57340), some (53312, 56252), some (54336, 57276),
  some (57344, 60412), some (58368, 61436), some (57408, 60348), some (58432, 61372),
  some (61440, 64508), some (62464, 65532), some (61504, 64444), some (62528, 65468),
  some (65536, 68604), some (66560, 69628), some (65600, 68540), some (66624, 69564),
  some (69632, 72700), some (70656, 73724), some (69696, 72636), some (70720, 73660),
  some (73728, 76796), some (74752, 77820), some (73792, 76732), some (74816, 77756),
  some (77824, 80892), some (78848, 81916), some (77888, 80828), some (78912, 81852),
  some (49152, 53232), some (53248, 57328), some (57344, 61424), some (61440, 65520),
  some (65536, 69616), some (69632, 73712), some (73728, 77808), some (77824, 81904)
]
private noncomputable def pivGuidesTable : List (Option ParityIvGuide) := [none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 206) (.dag 206)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 206) (.dag 206)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 213) (.dag 213)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 213) (.dag 213)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 220) (.dag 220)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 220) (.dag 220)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 227) (.dag 227)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.add32 (.dag 227) (.dag 227)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 229) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 229) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 230) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 230) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 231) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 231) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 232) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 232) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 234) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 234) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 235) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 235) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 236) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 236) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 237) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 237) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.dag 239) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 239) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 241) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 241) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 243) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 243) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 245) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.dag 245) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 247) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 247) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 249) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 249) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 251) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 251) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 253) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 253) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.dag 254) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 254) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 255) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 255) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 256) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 256) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 257) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.dag 257) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 259) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 259) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 261) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 261) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 263) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 263) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 265) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 265) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 266) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 266) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 267) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 267) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 268) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 268) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 269) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 269) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.dag 270) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 270) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 271) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 271) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 272) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 272) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.dag 273) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.dag 273) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 274) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 274) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 275) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 275) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 276) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 276) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 277) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 277) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 278) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 278) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 279) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 279) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 280) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 280) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 281) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 281) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 283) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 283) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 284) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 284) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 285) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 285) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 286) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 286) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 288) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 288) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 289) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 289) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 290) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 290) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 291) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 291) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 239) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 239) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 241) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 241) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 243) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 243) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 245) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.add32 (.dag 245) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 247) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 249) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 251) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 253) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 254) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 254) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 255) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 255) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 256) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 256) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 257) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.add32 (.dag 257) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.dag 292) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 292) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 293) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 293) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 294) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 294) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 295) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 295) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.dag 259) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 259) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 261) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 261) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 263) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 263) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 265) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 265) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 270) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 270) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 271) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 271) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 272) (.const)) (.shl32 (.shl32 (.dag 38))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 272) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 273) (.const)) (.shl32 (.shl32 (.dag 38))))) (.add32SplitPar 16384 (.add32 (.add32 (.dag 273) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))))))))))), some (.selp (.add32 (.add32 (.dag 274) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 274) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 275) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 275) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 276) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.dag 276) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.dag 277) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.dag 277) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 278) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 278) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 279) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 279) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 280) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 280) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 281) (.const)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.dag 281) (.const)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.add32 (.const) (.add32 (.dag 308) (.dag 308))), some (.add32 (.add32 (.const) (.add32 (.dag 308) (.dag 308))) (.const)), some (.dag 315), some (.add32 (.dag 315) (.const)), some (.dag 319), some (.add32 (.dag 319) (.const)), some (.dag 320), some (.add32 (.dag 320) (.const)), some (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 323) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 323) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 325) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 325) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 327) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 327) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 329) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 329) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 330) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 330) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 331) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 331) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 332) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 332) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 333) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 333) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 336) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 336) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 339) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 339) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 342) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 342) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 345) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 345) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 206) (.dag 206)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 213) (.dag 213)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.dag 220) (.dag 220)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.dag 227) (.dag 227)) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 348) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 348) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 350) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 350) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 352) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 352) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 354) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 354) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 355) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 355) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 356) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 356) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 357) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 357) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 358) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 358) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 359) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 359) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 360) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 360) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 361) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 361) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 362) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 362) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.parBufFlip (.add32 (.dag 10) (.dag 10)) 16384) (.selp (.add32 (.parBufFlip (.add32 (.dag 10) (.dag 10)) 16384) (.const)) (.selp (.add32 (.parBufFlip (.add32 (.dag 10) (.dag 10)) 16384) (.const)) (.add32 (.parBufFlip (.add32 (.dag 10) (.dag 10)) 16384) (.const))))), some (.dag 364), some (.dag 366), some (.dag 367), some (.dag 368), some (.dag 369), some (.dag 370), some (.dag 372), some (.add32 (.dag 372) (.const)), some (.selp (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.shl32 (.dag 17))) (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 493) (.shl32 (.dag 17))) (.selp (.add32 (.dag 500) (.shl32 (.dag 17))) (.selp (.add32 (.dag 507) (.shl32 (.dag 17))) (.selp (.add32 (.dag 514) (.shl32 (.dag 17))) (.selp (.add32 (.dag 521) (.shl32 (.dag 17))) (.selp (.add32 (.dag 528) (.shl32 (.dag 17))) (.selp (.add32 (.dag 535) (.shl32 (.dag 17))) (.add32 (.dag 542) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 616) (.shl32 (.dag 17))) (.selp (.add32 (.dag 618) (.shl32 (.dag 17))) (.selp (.add32 (.dag 620) (.shl32 (.dag 17))) (.selp (.add32 (.dag 622) (.shl32 (.dag 17))) (.selp (.add32 (.dag 624) (.shl32 (.dag 17))) (.selp (.add32 (.dag 626) (.shl32 (.dag 17))) (.selp (.add32 (.dag 628) (.shl32 (.dag 17))) (.add32 (.dag 630) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 633) (.shl32 (.dag 17))) (.selp (.add32 (.dag 635) (.shl32 (.dag 17))) (.selp (.add32 (.dag 637) (.shl32 (.dag 17))) (.selp (.add32 (.dag 639) (.shl32 (.dag 17))) (.selp (.add32 (.dag 641) (.shl32 (.dag 17))) (.selp (.add32 (.dag 643) (.shl32 (.dag 17))) (.selp (.add32 (.dag 645) (.shl32 (.dag 17))) (.add32 (.dag 647) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 387) (.dag 387))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 402) (.dag 402))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 416) (.dag 416))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 430) (.dag 430))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 444) (.dag 444))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 458) (.dag 458))) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 472) (.dag 472))) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 486) (.dag 486))) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 650) (.shl32 (.dag 17))) (.selp (.add32 (.dag 652) (.shl32 (.dag 17))) (.selp (.add32 (.dag 654) (.shl32 (.dag 17))) (.selp (.add32 (.dag 656) (.shl32 (.dag 17))) (.selp (.add32 (.dag 658) (.shl32 (.dag 17))) (.selp (.add32 (.dag 660) (.shl32 (.dag 17))) (.selp (.add32 (.dag 662) (.shl32 (.dag 17))) (.add32 (.dag 664) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.selp (.add32 (.add32 (.dag 10) (.dag 10)) (.const)) (.add32 (.add32 (.dag 10) (.dag 10)) (.const))))), some (.selp (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 668) (.dag 668))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 671) (.dag 671))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 674) (.dag 674))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.const)) (.shl32 (.shl32 (.dag 38)))) (.add32 (.add32 (.add32 (.const) (.add32 (.dag 677) (.dag 677))) (.const)) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 680) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 680) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 683) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 683) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 686) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 686) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 689) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 689) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 691) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 691) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 693) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 693) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 695) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 695) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 697) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 697) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 698) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 698) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 699) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 699) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 700) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 700) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 701) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 701) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 702) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 702) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 703) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 703) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 704) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 704) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 705) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 705) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 706) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 706) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 707) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 707) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 708) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 708) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 709) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 709) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.dag 710) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 710) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 711) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 711) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 712) (.shl32 (.shl32 (.dag 38)))) (.selp (.add32 (.dag 712) (.shl32 (.add32 (.shl32 (.dag 38)) (.const)))) (.selp (.add32 (.dag 713) (.shl32 (.shl32 (.dag 38)))) (.add32 (.dag 713) (.shl32 (.add32 (.shl32 (.dag 38)) (.const))))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 714) (.shl32 (.dag 17))) (.selp (.add32 (.dag 715) (.shl32 (.dag 17))) (.selp (.add32 (.dag 716) (.shl32 (.dag 17))) (.selp (.add32 (.dag 717) (.shl32 (.dag 17))) (.selp (.add32 (.dag 718) (.shl32 (.dag 17))) (.selp (.add32 (.dag 719) (.shl32 (.dag 17))) (.selp (.add32 (.dag 720) (.shl32 (.dag 17))) (.add32 (.dag 721) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.dag 723) (.shl32 (.dag 17))) (.selp (.add32 (.dag 725) (.shl32 (.dag 17))) (.selp (.add32 (.dag 727) (.shl32 (.dag 17))) (.selp (.add32 (.dag 729) (.shl32 (.dag 17))) (.selp (.add32 (.dag 731) (.shl32 (.dag 17))) (.selp (.add32 (.dag 733) (.shl32 (.dag 17))) (.selp (.add32 (.dag 735) (.shl32 (.dag 17))) (.add32 (.dag 737) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 551) (.dag 551)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 560) (.dag 560)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 569) (.dag 569)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 578) (.dag 578)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 587) (.dag 587)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 596) (.dag 596)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.dag 605) (.dag 605)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.dag 614) (.dag 614)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32 (.dag 738) (.shl32 (.dag 17))) (.selp (.add32 (.dag 739) (.shl32 (.dag 17))) (.selp (.add32 (.dag 740) (.shl32 (.dag 17))) (.selp (.add32 (.dag 741) (.shl32 (.dag 17))) (.selp (.add32 (.dag 742) (.shl32 (.dag 17))) (.selp (.add32 (.dag 743) (.shl32 (.dag 17))) (.selp (.add32 (.dag 744) (.shl32 (.dag 17))) (.add32 (.dag 745) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 723) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 725) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 727) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 729) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 731) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 733) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 735) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.dag 737) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32 (.dag 747) (.shl32 (.dag 17))) (.selp (.add32 (.dag 748) (.shl32 (.dag 17))) (.selp (.add32 (.dag 749) (.shl32 (.dag 17))) (.selp (.add32 (.dag 750) (.shl32 (.dag 17))) (.selp (.add32 (.dag 751) (.shl32 (.dag 17))) (.selp (.add32 (.dag 752) (.shl32 (.dag 17))) (.selp (.add32 (.dag 753) (.shl32 (.dag 17))) (.add32 (.dag 754) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 723) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 725) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 727) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 729) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 731) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 733) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 735) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.dag 737) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32 (.dag 756) (.shl32 (.dag 17))) (.selp (.add32 (.dag 757) (.shl32 (.dag 17))) (.selp (.add32 (.dag 758) (.shl32 (.dag 17))) (.selp (.add32 (.dag 759) (.shl32 (.dag 17))) (.selp (.add32 (.dag 760) (.shl32 (.dag 17))) (.selp (.add32 (.dag 761) (.shl32 (.dag 17))) (.selp (.add32 (.dag 762) (.shl32 (.dag 17))) (.add32 (.dag 763) (.shl32 (.dag 17)))))))))), some (.selp (.add32 (.add32 (.dag 723) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 725) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 727) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 729) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 731) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 733) (.const)) (.shl32 (.dag 17))) (.selp (.add32 (.add32 (.dag 735) (.const)) (.shl32 (.dag 17))) (.add32 (.add32 (.dag 737) (.const)) (.shl32 (.dag 17)))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), some (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 551) (.dag 551)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 560) (.dag 560)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 569) (.dag 569)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 578) (.dag 578)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 587) (.dag 587)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 596) (.dag 596)) (.const)) (.shl32 (.dag 17)))) (.selp (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 605) (.dag 605)) (.const)) (.shl32 (.dag 17)))) (.add32SplitPar 16384 (.add32 (.add32 (.add32 (.dag 614) (.dag 614)) (.const)) (.shl32 (.dag 17))))))))))), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
private noncomputable def pivTable : List (Option ((ℤ × ℤ) × (ℤ × ℤ))) := [
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  some ((0, 8190), (16384, 24574)), some ((49152, 55294), (49152, 55294)),
  some ((51200, 57342), (51200, 57342)), some ((32, 8158), (16416, 24542)),
  some ((49184, 55262), (49184, 55262)), some ((51232, 57310), (51232, 57310)),
  some ((64, 8126), (16448, 24510)), some ((49216, 55230), (49216, 55230)),
  some ((51264, 57278), (51264, 57278)), some ((96, 8094), (16480, 24478)),
  some ((49248, 55198), (49248, 55198)), some ((51296, 57246), (51296, 57246)),
  some ((8192, 16382), (24576, 32766)), some ((57344, 63486), (57344, 63486)),
  some ((59392, 65534), (59392, 65534)), some ((8224, 16350), (24608, 32734)),
  some ((57376, 63454), (57376, 63454)), some ((59424, 65502), (59424, 65502)),
  some ((8256, 16318), (24640, 32702)), some ((57408, 63422), (57408, 63422)),
  some ((59456, 65470), (59456, 65470)), some ((8288, 16286), (24672, 32670)),
  some ((57440, 63390), (57440, 63390)), some ((59488, 65438), (59488, 65438)),
  some ((73728, 80892), (73728, 80892)), some ((74752, 81916), (74752, 81916)),
  some ((73744, 80876), (73744, 80876)), some ((74768, 81900), (74768, 81900)),
  some ((73760, 80860), (73760, 80860)), some ((74784, 81884), (74784, 81884)),
  some ((73776, 80844), (73776, 80844)), some ((74800, 81868), (74800, 81868)),
  some ((32768, 40958), (32768, 40958)), some ((32800, 40926), (32800, 40926)),
  some ((32832, 40894), (32832, 40894)), some ((32864, 40862), (32864, 40862)),
  some ((40960, 49150), (40960, 49150)), some ((40992, 49118), (40992, 49118)),
  some ((41024, 49086), (41024, 49086)), some ((41056, 49054), (41056, 49054)),
  some ((16384, 32752), (0, 16368)), some ((65536, 72700), (65536, 72700)),
  some ((66560, 73724), (66560, 73724)), some ((65552, 72684), (65552, 72684)),
  some ((66576, 73708), (66576, 73708)), some ((65568, 72668), (65568, 72668)),
  some ((66592, 73692), (66592, 73692)), some ((65584, 72652), (65584, 72652)),
  some ((66608, 73676), (66608, 73676)), some ((73728, 75774), (73728, 75774)),
  some ((73792, 75710), (73792, 75710)), some ((32768, 34814), (32768, 34814)),
  some ((40960, 43006), (40960, 43006)), some ((75776, 77822), (75776, 77822)),
  some ((75840, 77758), (75840, 77758)), some ((34816, 36862), (34816, 36862)),
  some ((43008, 45054), (43008, 45054)), some ((77824, 79870), (77824, 79870)),
  some ((77888, 79806), (77888, 79806)), some ((36864, 38910), (36864, 38910)),
  some ((45056, 47102), (45056, 47102)), some ((79872, 81918), (79872, 81918)),
  some ((79936, 81854), (79936, 81854)), some ((38912, 40958), (38912, 40958)),
  some ((47104, 49150), (47104, 49150)), some ((32768, 49136), (32768, 49136)),
  some ((65536, 69630), (65536, 69630)), some ((69632, 73726), (69632, 73726)),
  some ((49152, 51198), (49152, 51198)), some ((57344, 59390), (57344, 59390)),
  some ((65568, 69598), (65568, 69598)), some ((69664, 73694), (69664, 73694)),
  some ((51200, 53246), (51200, 53246)), some ((59392, 61438), (59392, 61438)),
  some ((65600, 69566), (65600, 69566)), some ((69696, 73662), (69696, 73662)),
  some ((53248, 55294), (53248, 55294)), some ((61440, 63486), (61440, 63486)),
  some ((65632, 69534), (65632, 69534)), some ((69728, 73630), (69728, 73630)),
  some ((55296, 57342), (55296, 57342)), some ((63488, 65534), (63488, 65534)),
  some ((65536, 67582), (65536, 67582)), some ((65600, 67518), (65600, 67518)),
  some ((0, 2046), (16384, 18430)), some ((8192, 10238), (24576, 26622)),
  some ((67584, 69630), (67584, 69630)), some ((67648, 69566), (67648, 69566)),
  some ((2048, 4094), (18432, 20478)), some ((10240, 12286), (26624, 28670)),
  some ((69632, 71678), (69632, 71678)), some ((69696, 71614), (69696, 71614)),
  some ((4096, 6142), (20480, 22526)), some ((12288, 14334), (28672, 30718)),
  some ((71680, 73726), (71680, 73726)), some ((71744, 73662), (71744, 73662)),
  some ((6144, 8190), (22528, 24574)), some ((14336, 16382), (30720, 32766)),
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none,
  none, none
]
private noncomputable def addrPool : List (List (Nat × ℤ)) := [
  [
      (0,65536), (1,73728), (2,69632), (3,77824), (4,65552), (5,73744), (6,69648), (7,77840), (8,65568), (9,73760), (10,69664), (11,77856), (12,65584), (13,73776), (14,69680), (15,77872),
      (16,65600), (17,73792), (18,69696), (19,77888), (20,65616), (21,73808), (22,69712), (23,77904), (24,65632), (25,73824), (26,69728), (27,77920), (28,65648), (29,73840), (30,69744), (31,77936),
      (32,65680), (33,73872), (34,69776), (35,77968), (36,65664), (37,73856), (38,69760), (39,77952), (40,65712), (41,73904), (42,69808), (43,78000), (44,65696), (45,73888), (46,69792), (47,77984),
      (48,65744), (49,73936), (50,69840), (51,78032), (52,65728), (53,73920), (54,69824), (55,78016), (56,65776), (57,73968), (58,69872), (59,78064), (60,65760), (61,73952), (62,69856), (63,78048),
      (64,65824), (65,74016), (66,69920), (67,78112), (68,65840), (69,74032), (70,69936), (71,78128), (72,65792), (73,73984), (74,69888), (75,78080), (76,65808), (77,74000), (78,69904), (79,78096),
      (80,65888), (81,74080), (82,69984), (83,78176), (84,65904), (85,74096), (86,70000), (87,78192), (88,65856), (89,74048), (90,69952), (91,78144), (92,65872), (93,74064), (94,69968), (95,78160),
      (96,65968), (97,74160), (98,70064), (99,78256), (100,65952), (101,74144), (102,70048), (103,78240), (104,65936), (105,74128), (106,70032), (107,78224), (108,65920), (109,74112), (110,70016), (111,78208),
      (112,66032), (113,74224), (114,70128), (115,78320), (116,66016), (117,74208), (118,70112), (119,78304), (120,66000), (121,74192), (122,70096), (123,78288), (124,65984), (125,74176), (126,70080), (127,78272),
      (128,66112), (129,74304), (130,70208), (131,78400), (132,66128), (133,74320), (134,70224), (135,78416), (136,66144), (137,74336), (138,70240), (139,78432), (140,66160), (141,74352), (142,70256), (143,78448),
      (144,66048), (145,74240), (146,70144), (147,78336), (148,66064), (149,74256), (150,70160), (151,78352), (152,66080), (153,74272), (154,70176), (155,78368), (156,66096), (157,74288), (158,70192), (159,78384),
      (160,66256), (161,74448), (162,70352), (163,78544), (164,66240), (165,74432), (166,70336), (167,78528), (168,66288), (169,74480), (170,70384), (171,78576), (172,66272), (173,74464), (174,70368), (175,78560),
      (176,66192), (177,74384), (178,70288), (179,78480), (180,66176), (181,74368), (182,70272), (183,78464), (184,66224), (185,74416), (186,70320), (187,78512), (188,66208), (189,74400), (190,70304), (191,78496),
      (192,66400), (193,74592), (194,70496), (195,78688), (196,66416), (197,74608), (198,70512), (199,78704), (200,66368), (201,74560), (202,70464), (203,78656), (204,66384), (205,74576), (206,70480), (207,78672),
      (208,66336), (209,74528), (210,70432), (211,78624), (212,66352), (213,74544), (214,70448), (215,78640), (216,66304), (217,74496), (218,70400), (219,78592), (220,66320), (221,74512), (222,70416), (223,78608),
      (224,66544), (225,74736), (226,70640), (227,78832), (228,66528), (229,74720), (230,70624), (231,78816), (232,66512), (233,74704), (234,70608), (235,78800), (236,66496), (237,74688), (238,70592), (239,78784),
      (240,66480), (241,74672), (242,70576), (243,78768), (244,66464), (245,74656), (246,70560), (247,78752), (248,66448), (249,74640), (250,70544), (251,78736), (252,66432), (253,74624), (254,70528), (255,78720),
      (256,66560), (257,74752), (258,70656), (259,78848), (260,66576), (261,74768), (262,70672), (263,78864), (264,66592), (265,74784), (266,70688), (267,78880), (268,66608), (269,74800), (270,70704), (271,78896),
      (272,66624), (273,74816), (274,70720), (275,78912), (276,66640), (277,74832), (278,70736), (279,78928), (280,66656), (281,74848), (282,70752), (283,78944), (284,66672), (285,74864), (286,70768), (287,78960),
      (288,66704), (289,74896), (290,70800), (291,78992), (292,66688), (293,74880), (294,70784), (295,78976), (296,66736), (297,74928), (298,70832), (299,79024), (300,66720), (301,74912), (302,70816), (303,79008),
      (304,66768), (305,74960), (306,70864), (307,79056), (308,66752), (309,74944), (310,70848), (311,79040), (312,66800), (313,74992), (314,70896), (315,79088), (316,66784), (317,74976), (318,70880), (319,79072),
      (320,66848), (321,75040), (322,70944), (323,79136), (324,66864), (325,75056), (326,70960), (327,79152), (328,66816), (329,75008), (330,70912), (331,79104), (332,66832), (333,75024), (334,70928), (335,79120),
      (336,66912), (337,75104), (338,71008), (339,79200), (340,66928), (341,75120), (342,71024), (343,79216), (344,66880), (345,75072), (346,70976), (347,79168), (348,66896), (349,75088), (350,70992), (351,79184),
      (352,66992), (353,75184), (354,71088), (355,79280), (356,66976), (357,75168), (358,71072), (359,79264), (360,66960), (361,75152), (362,71056), (363,79248), (364,66944), (365,75136), (366,71040), (367,79232),
      (368,67056), (369,75248), (370,71152), (371,79344), (372,67040), (373,75232), (374,71136), (375,79328), (376,67024), (377,75216), (378,71120), (379,79312), (380,67008), (381,75200), (382,71104), (383,79296),
      (384,67136), (385,75328), (386,71232), (387,79424), (388,67152), (389,75344), (390,71248), (391,79440), (392,67168), (393,75360), (394,71264), (395,79456), (396,67184), (397,75376), (398,71280), (399,79472),
      (400,67072), (401,75264), (402,71168), (403,79360), (404,67088), (405,75280), (406,71184), (407,79376), (408,67104), (409,75296), (410,71200), (411,79392), (412,67120), (413,75312), (414,71216), (415,79408),
      (416,67280), (417,75472), (418,71376), (419,79568), (420,67264), (421,75456), (422,71360), (423,79552), (424,67312), (425,75504), (426,71408), (427,79600), (428,67296), (429,75488), (430,71392), (431,79584),
      (432,67216), (433,75408), (434,71312), (435,79504), (436,67200), (437,75392), (438,71296), (439,79488), (440,67248), (441,75440), (442,71344), (443,79536), (444,67232), (445,75424), (446,71328), (447,79520),
      (448,67424), (449,75616), (450,71520), (451,79712), (452,67440), (453,75632), (454,71536), (455,79728), (456,67392), (457,75584), (458,71488), (459,79680), (460,67408), (461,75600), (462,71504), (463,79696),
      (464,67360), (465,75552), (466,71456), (467,79648), (468,67376), (469,75568), (470,71472), (471,79664), (472,67328), (473,75520), (474,71424), (475,79616), (476,67344), (477,75536), (478,71440), (479,79632),
      (480,67568), (481,75760), (482,71664), (483,79856), (484,67552), (485,75744), (486,71648), (487,79840), (488,67536), (489,75728), (490,71632), (491,79824), (492,67520), (493,75712), (494,71616), (495,79808),
      (496,67504), (497,75696), (498,71600), (499,79792), (500,67488), (501,75680), (502,71584), (503,79776), (504,67472), (505,75664), (506,71568), (507,79760), (508,67456), (509,75648), (510,71552), (511,79744),
      (512,67584), (513,75776), (514,71680), (515,79872), (516,67600), (517,75792), (518,71696), (519,79888), (520,67616), (521,75808), (522,71712), (523,79904), (524,67632), (525,75824), (526,71728), (527,79920),
      (528,67648), (529,75840), (530,71744), (531,79936), (532,67664), (533,75856), (534,71760), (535,79952), (536,67680), (537,75872), (538,71776), (539,79968), (540,67696), (541,75888), (542,71792), (543,79984),
      (544,67728), (545,75920), (546,71824), (547,80016), (548,67712), (549,75904), (550,71808), (551,80000), (552,67760), (553,75952), (554,71856), (555,80048), (556,67744), (557,75936), (558,71840), (559,80032),
      (560,67792), (561,75984), (562,71888), (563,80080), (564,67776), (565,75968), (566,71872), (567,80064), (568,67824), (569,76016), (570,71920), (571,80112), (572,67808), (573,76000), (574,71904), (575,80096),
      (576,67872), (577,76064), (578,71968), (579,80160), (580,67888), (581,76080), (582,71984), (583,80176), (584,67840), (585,76032), (586,71936), (587,80128), (588,67856), (589,76048), (590,71952), (591,80144),
      (592,67936), (593,76128), (594,72032), (595,80224), (596,67952), (597,76144), (598,72048), (599,80240), (600,67904), (601,76096), (602,72000), (603,80192), (604,67920), (605,76112), (606,72016), (607,80208),
      (608,68016), (609,76208), (610,72112), (611,80304), (612,68000), (613,76192), (614,72096), (615,80288), (616,67984), (617,76176), (618,72080), (619,80272), (620,67968), (621,76160), (622,72064), (623,80256),
      (624,68080), (625,76272), (626,72176), (627,80368), (628,68064), (629,76256), (630,72160), (631,80352), (632,68048), (633,76240), (634,72144), (635,80336), (636,68032), (637,76224), (638,72128), (639,80320),
      (640,68160), (641,76352), (642,72256), (643,80448), (644,68176), (645,76368), (646,72272), (647,80464), (648,68192), (649,76384), (650,72288), (651,80480), (652,68208), (653,76400), (654,72304), (655,80496),
      (656,68096), (657,76288), (658,72192), (659,80384), (660,68112), (661,76304), (662,72208), (663,80400), (664,68128), (665,76320), (666,72224), (667,80416), (668,68144), (669,76336), (670,72240), (671,80432),
      (672,68304), (673,76496), (674,72400), (675,80592), (676,68288), (677,76480), (678,72384), (679,80576), (680,68336), (681,76528), (682,72432), (683,80624), (684,68320), (685,76512), (686,72416), (687,80608),
      (688,68240), (689,76432), (690,72336), (691,80528), (692,68224), (693,76416), (694,72320), (695,80512), (696,68272), (697,76464), (698,72368), (699,80560), (700,68256), (701,76448), (702,72352), (703,80544),
      (704,68448), (705,76640), (706,72544), (707,80736), (708,68464), (709,76656), (710,72560), (711,80752), (712,68416), (713,76608), (714,72512), (715,80704), (716,68432), (717,76624), (718,72528), (719,80720),
      (720,68384), (721,76576), (722,72480), (723,80672), (724,68400), (725,76592), (726,72496), (727,80688), (728,68352), (729,76544), (730,72448), (731,80640), (732,68368), (733,76560), (734,72464), (735,80656),
      (736,68592), (737,76784), (738,72688), (739,80880), (740,68576), (741,76768), (742,72672), (743,80864), (744,68560), (745,76752), (746,72656), (747,80848), (748,68544), (749,76736), (750,72640), (751,80832),
      (752,68528), (753,76720), (754,72624), (755,80816), (756,68512), (757,76704), (758,72608), (759,80800), (760,68496), (761,76688), (762,72592), (763,80784), (764,68480), (765,76672), (766,72576), (767,80768),
      (768,68608), (769,76800), (770,72704), (771,80896), (772,68624), (773,76816), (774,72720), (775,80912), (776,68640), (777,76832), (778,72736), (779,80928), (780,68656), (781,76848), (782,72752), (783,80944),
      (784,68672), (785,76864), (786,72768), (787,80960), (788,68688), (789,76880), (790,72784), (791,80976), (792,68704), (793,76896), (794,72800), (795,80992), (796,68720), (797,76912), (798,72816), (799,81008),
      (800,68752), (801,76944), (802,72848), (803,81040), (804,68736), (805,76928), (806,72832), (807,81024), (808,68784), (809,76976), (810,72880), (811,81072), (812,68768), (813,76960), (814,72864), (815,81056),
      (816,68816), (817,77008), (818,72912), (819,81104), (820,68800), (821,76992), (822,72896), (823,81088), (824,68848), (825,77040), (826,72944), (827,81136), (828,68832), (829,77024), (830,72928), (831,81120),
      (832,68896), (833,77088), (834,72992), (835,81184), (836,68912), (837,77104), (838,73008), (839,81200), (840,68864), (841,77056), (842,72960), (843,81152), (844,68880), (845,77072), (846,72976), (847,81168),
      (848,68960), (849,77152), (850,73056), (851,81248), (852,68976), (853,77168), (854,73072), (855,81264), (856,68928), (857,77120), (858,73024), (859,81216), (860,68944), (861,77136), (862,73040), (863,81232),
      (864,69040), (865,77232), (866,73136), (867,81328), (868,69024), (869,77216), (870,73120), (871,81312), (872,69008), (873,77200), (874,73104), (875,81296), (876,68992), (877,77184), (878,73088), (879,81280),
      (880,69104), (881,77296), (882,73200), (883,81392), (884,69088), (885,77280), (886,73184), (887,81376), (888,69072), (889,77264), (890,73168), (891,81360), (892,69056), (893,77248), (894,73152), (895,81344),
      (896,69184), (897,77376), (898,73280), (899,81472), (900,69200), (901,77392), (902,73296), (903,81488), (904,69216), (905,77408), (906,73312), (907,81504), (908,69232), (909,77424), (910,73328), (911,81520),
      (912,69120), (913,77312), (914,73216), (915,81408), (916,69136), (917,77328), (918,73232), (919,81424), (920,69152), (921,77344), (922,73248), (923,81440), (924,69168), (925,77360), (926,73264), (927,81456),
      (928,69328), (929,77520), (930,73424), (931,81616), (932,69312), (933,77504), (934,73408), (935,81600), (936,69360), (937,77552), (938,73456), (939,81648), (940,69344), (941,77536), (942,73440), (943,81632),
      (944,69264), (945,77456), (946,73360), (947,81552), (948,69248), (949,77440), (950,73344), (951,81536), (952,69296), (953,77488), (954,73392), (955,81584), (956,69280), (957,77472), (958,73376), (959,81568),
      (960,69472), (961,77664), (962,73568), (963,81760), (964,69488), (965,77680), (966,73584), (967,81776), (968,69440), (969,77632), (970,73536), (971,81728), (972,69456), (973,77648), (974,73552), (975,81744),
      (976,69408), (977,77600), (978,73504), (979,81696), (980,69424), (981,77616), (982,73520), (983,81712), (984,69376), (985,77568), (986,73472), (987,81664), (988,69392), (989,77584), (990,73488), (991,81680),
      (992,69616), (993,77808), (994,73712), (995,81904), (996,69600), (997,77792), (998,73696), (999,81888), (1000,69584), (1001,77776), (1002,73680), (1003,81872), (1004,69568), (1005,77760), (1006,73664), (1007,81856),
      (1008,69552), (1009,77744), (1010,73648), (1011,81840), (1012,69536), (1013,77728), (1014,73632), (1015,81824), (1016,69520), (1017,77712), (1018,73616), (1019,81808), (1020,69504), (1021,77696), (1022,73600), (1023,81792)
    ],
  [
      (0,0), (1,4), (2,8), (3,12), (4,144), (5,148), (6,152), (7,156), (8,288), (9,292), (10,296), (11,300), (12,432), (13,436), (14,440), (15,444),
      (16,576), (17,580), (18,584), (19,588), (20,720), (21,724), (22,728), (23,732), (24,864), (25,868), (26,872), (27,876), (28,1008), (29,1012), (30,1016), (31,1020),
      (32,2048), (33,2052), (34,2056), (35,2060), (36,2192), (37,2196), (38,2200), (39,2204), (40,2336), (41,2340), (42,2344), (43,2348), (44,2480), (45,2484), (46,2488), (47,2492),
      (48,2624), (49,2628), (50,2632), (51,2636), (52,2768), (53,2772), (54,2776), (55,2780), (56,2912), (57,2916), (58,2920), (59,2924), (60,3056), (61,3060), (62,3064), (63,3068),
      (64,4096), (65,4100), (66,4104), (67,4108), (68,4240), (69,4244), (70,4248), (71,4252), (72,4384), (73,4388), (74,4392), (75,4396), (76,4528), (77,4532), (78,4536), (79,4540),
      (80,4672), (81,4676), (82,4680), (83,4684), (84,4816), (85,4820), (86,4824), (87,4828), (88,4960), (89,4964), (90,4968), (91,4972), (92,5104), (93,5108), (94,5112), (95,5116),
      (96,6144), (97,6148), (98,6152), (99,6156), (100,6288), (101,6292), (102,6296), (103,6300), (104,6432), (105,6436), (106,6440), (107,6444), (108,6576), (109,6580), (110,6584), (111,6588),
      (112,6720), (113,6724), (114,6728), (115,6732), (116,6864), (117,6868), (118,6872), (119,6876), (120,7008), (121,7012), (122,7016), (123,7020), (124,7152), (125,7156), (126,7160), (127,7164),
      (128,64), (129,68), (130,72), (131,76), (132,208), (133,212), (134,216), (135,220), (136,352), (137,356), (138,360), (139,364), (140,496), (141,500), (142,504), (143,508),
      (144,512), (145,516), (146,520), (147,524), (148,656), (149,660), (150,664), (151,668), (152,800), (153,804), (154,808), (155,812), (156,944), (157,948), (158,952), (159,956),
      (160,2112), (161,2116), (162,2120), (163,2124), (164,2256), (165,2260), (166,2264), (167,2268), (168,2400), (169,2404), (170,2408), (171,2412), (172,2544), (173,2548), (174,2552), (175,2556),
      (176,2560), (177,2564), (178,2568), (179,2572), (180,2704), (181,2708), (182,2712), (183,2716), (184,2848), (185,2852), (186,2856), (187,2860), (188,2992), (189,2996), (190,3000), (191,3004),
      (192,4160), (193,4164), (194,4168), (195,4172), (196,4304), (197,4308), (198,4312), (199,4316), (200,4448), (201,4452), (202,4456), (203,4460), (204,4592), (205,4596), (206,4600), (207,4604),
      (208,4608), (209,4612), (210,4616), (211,4620), (212,4752), (213,4756), (214,4760), (215,4764), (216,4896), (217,4900), (218,4904), (219,4908), (220,5040), (221,5044), (222,5048), (223,5052),
      (224,6208), (225,6212), (226,6216), (227,6220), (228,6352), (229,6356), (230,6360), (231,6364), (232,6496), (233,6500), (234,6504), (235,6508), (236,6640), (237,6644), (238,6648), (239,6652),
      (240,6656), (241,6660), (242,6664), (243,6668), (244,6800), (245,6804), (246,6808), (247,6812), (248,6944), (249,6948), (250,6952), (251,6956), (252,7088), (253,7092), (254,7096), (255,7100)
    ],
  [
      (0,73744), (1,73748), (2,73752), (3,73756), (4,73856), (5,73860), (6,73864), (7,73868), (8,74032), (9,74036), (10,74040), (11,74044), (12,74144), (13,74148), (14,74152), (15,74156),
      (16,74320), (17,74324), (18,74328), (19,74332), (20,74432), (21,74436), (22,74440), (23,74444), (24,74608), (25,74612), (26,74616), (27,74620), (28,74720), (29,74724), (30,74728), (31,74732),
      (32,75792), (33,75796), (34,75800), (35,75804), (36,75904), (37,75908), (38,75912), (39,75916), (40,76080), (41,76084), (42,76088), (43,76092), (44,76192), (45,76196), (46,76200), (47,76204),
      (48,76368), (49,76372), (50,76376), (51,76380), (52,76480), (53,76484), (54,76488), (55,76492), (56,76656), (57,76660), (58,76664), (59,76668), (60,76768), (61,76772), (62,76776), (63,76780),
      (64,77840), (65,77844), (66,77848), (67,77852), (68,77952), (69,77956), (70,77960), (71,77964), (72,78128), (73,78132), (74,78136), (75,78140), (76,78240), (77,78244), (78,78248), (79,78252),
      (80,78416), (81,78420), (82,78424), (83,78428), (84,78528), (85,78532), (86,78536), (87,78540), (88,78704), (89,78708), (90,78712), (91,78716), (92,78816), (93,78820), (94,78824), (95,78828),
      (96,79888), (97,79892), (98,79896), (99,79900), (100,80000), (101,80004), (102,80008), (103,80012), (104,80176), (105,80180), (106,80184), (107,80188), (108,80288), (109,80292), (110,80296), (111,80300),
      (112,80464), (113,80468), (114,80472), (115,80476), (116,80576), (117,80580), (118,80584), (119,80588), (120,80752), (121,80756), (122,80760), (123,80764), (124,80864), (125,80868), (126,80872), (127,80876),
      (128,73808), (129,73812), (130,73816), (131,73820), (132,73920), (133,73924), (134,73928), (135,73932), (136,74096), (137,74100), (138,74104), (139,74108), (140,74208), (141,74212), (142,74216), (143,74220),
      (144,74256), (145,74260), (146,74264), (147,74268), (148,74368), (149,74372), (150,74376), (151,74380), (152,74544), (153,74548), (154,74552), (155,74556), (156,74656), (157,74660), (158,74664), (159,74668),
      (160,75856), (161,75860), (162,75864), (163,75868), (164,75968), (165,75972), (166,75976), (167,75980), (168,76144), (169,76148), (170,76152), (171,76156), (172,76256), (173,76260), (174,76264), (175,76268),
      (176,76304), (177,76308), (178,76312), (179,76316), (180,76416), (181,76420), (182,76424), (183,76428), (184,76592), (185,76596), (186,76600), (187,76604), (188,76704), (189,76708), (190,76712), (191,76716),
      (192,77904), (193,77908), (194,77912), (195,77916), (196,78016), (197,78020), (198,78024), (199,78028), (200,78192), (201,78196), (202,78200), (203,78204), (204,78304), (205,78308), (206,78312), (207,78316),
      (208,78352), (209,78356), (210,78360), (211,78364), (212,78464), (213,78468), (214,78472), (215,78476), (216,78640), (217,78644), (218,78648), (219,78652), (220,78752), (221,78756), (222,78760), (223,78764),
      (224,79952), (225,79956), (226,79960), (227,79964), (228,80064), (229,80068), (230,80072), (231,80076), (232,80240), (233,80244), (234,80248), (235,80252), (236,80352), (237,80356), (238,80360), (239,80364),
      (240,80400), (241,80404), (242,80408), (243,80412), (244,80512), (245,80516), (246,80520), (247,80524), (248,80688), (249,80692), (250,80696), (251,80700), (252,80800), (253,80804), (254,80808), (255,80812)
    ],
  [
      (0,73760), (1,73764), (2,73768), (3,73772), (4,73904), (5,73908), (6,73912), (7,73916), (8,73984), (9,73988), (10,73992), (11,73996), (12,74128), (13,74132), (14,74136), (15,74140),
      (16,74336), (17,74340), (18,74344), (19,74348), (20,74480), (21,74484), (22,74488), (23,74492), (24,74560), (25,74564), (26,74568), (27,74572), (28,74704), (29,74708), (30,74712), (31,74716),
      (32,75808), (33,75812), (34,75816), (35,75820), (36,75952), (37,75956), (38,75960), (39,75964), (40,76032), (41,76036), (42,76040), (43,76044), (44,76176), (45,76180), (46,76184), (47,76188),
      (48,76384), (49,76388), (50,76392), (51,76396), (52,76528), (53,76532), (54,76536), (55,76540), (56,76608), (57,76612), (58,76616), (59,76620), (60,76752), (61,76756), (62,76760), (63,76764),
      (64,77856), (65,77860), (66,77864), (67,77868), (68,78000), (69,78004), (70,78008), (71,78012), (72,78080), (73,78084), (74,78088), (75,78092), (76,78224), (77,78228), (78,78232), (79,78236),
      (80,78432), (81,78436), (82,78440), (83,78444), (84,78576), (85,78580), (86,78584), (87,78588), (88,78656), (89,78660), (90,78664), (91,78668), (92,78800), (93,78804), (94,78808), (95,78812),
      (96,79904), (97,79908), (98,79912), (99,79916), (100,80048), (101,80052), (102,80056), (103,80060), (104,80128), (105,80132), (106,80136), (107,80140), (108,80272), (109,80276), (110,80280), (111,80284),
      (112,80480), (113,80484), (114,80488), (115,80492), (116,80624), (117,80628), (118,80632), (119,80636), (120,80704), (121,80708), (122,80712), (123,80716), (124,80848), (125,80852), (126,80856), (127,80860),
      (128,73824), (129,73828), (130,73832), (131,73836), (132,73968), (133,73972), (134,73976), (135,73980), (136,74048), (137,74052), (138,74056), (139,74060), (140,74192), (141,74196), (142,74200), (143,74204),
      (144,74272), (145,74276), (146,74280), (147,74284), (148,74416), (149,74420), (150,74424), (151,74428), (152,74496), (153,74500), (154,74504), (155,74508), (156,74640), (157,74644), (158,74648), (159,74652),
      (160,75872), (161,75876), (162,75880), (163,75884), (164,76016), (165,76020), (166,76024), (167,76028), (168,76096), (169,76100), (170,76104), (171,76108), (172,76240), (173,76244), (174,76248), (175,76252),
      (176,76320), (177,76324), (178,76328), (179,76332), (180,76464), (181,76468), (182,76472), (183,76476), (184,76544), (185,76548), (186,76552), (187,76556), (188,76688), (189,76692), (190,76696), (191,76700),
      (192,77920), (193,77924), (194,77928), (195,77932), (196,78064), (197,78068), (198,78072), (199,78076), (200,78144), (201,78148), (202,78152), (203,78156), (204,78288), (205,78292), (206,78296), (207,78300),
      (208,78368), (209,78372), (210,78376), (211,78380), (212,78512), (213,78516), (214,78520), (215,78524), (216,78592), (217,78596), (218,78600), (219,78604), (220,78736), (221,78740), (222,78744), (223,78748),
      (224,79968), (225,79972), (226,79976), (227,79980), (228,80112), (229,80116), (230,80120), (231,80124), (232,80192), (233,80196), (234,80200), (235,80204), (236,80336), (237,80340), (238,80344), (239,80348),
      (240,80416), (241,80420), (242,80424), (243,80428), (244,80560), (245,80564), (246,80568), (247,80572), (248,80640), (249,80644), (250,80648), (251,80652), (252,80784), (253,80788), (254,80792), (255,80796)
    ],
  [
      (0,73776), (1,73780), (2,73784), (3,73788), (4,73888), (5,73892), (6,73896), (7,73900), (8,74000), (9,74004), (10,74008), (11,74012), (12,74112), (13,74116), (14,74120), (15,74124),
      (16,74352), (17,74356), (18,74360), (19,74364), (20,74464), (21,74468), (22,74472), (23,74476), (24,74576), (25,74580), (26,74584), (27,74588), (28,74688), (29,74692), (30,74696), (31,74700),
      (32,75824), (33,75828), (34,75832), (35,75836), (36,75936), (37,75940), (38,75944), (39,75948), (40,76048), (41,76052), (42,76056), (43,76060), (44,76160), (45,76164), (46,76168), (47,76172),
      (48,76400), (49,76404), (50,76408), (51,76412), (52,76512), (53,76516), (54,76520), (55,76524), (56,76624), (57,76628), (58,76632), (59,76636), (60,76736), (61,76740), (62,76744), (63,76748),
      (64,77872), (65,77876), (66,77880), (67,77884), (68,77984), (69,77988), (70,77992), (71,77996), (72,78096), (73,78100), (74,78104), (75,78108), (76,78208), (77,78212), (78,78216), (79,78220),
      (80,78448), (81,78452), (82,78456), (83,78460), (84,78560), (85,78564), (86,78568), (87,78572), (88,78672), (89,78676), (90,78680), (91,78684), (92,78784), (93,78788), (94,78792), (95,78796),
      (96,79920), (97,79924), (98,79928), (99,79932), (100,80032), (101,80036), (102,80040), (103,80044), (104,80144), (105,80148), (106,80152), (107,80156), (108,80256), (109,80260), (110,80264), (111,80268),
      (112,80496), (113,80500), (114,80504), (115,80508), (116,80608), (117,80612), (118,80616), (119,80620), (120,80720), (121,80724), (122,80728), (123,80732), (124,80832), (125,80836), (126,80840), (127,80844),
      (128,73840), (129,73844), (130,73848), (131,73852), (132,73952), (133,73956), (134,73960), (135,73964), (136,74064), (137,74068), (138,74072), (139,74076), (140,74176), (141,74180), (142,74184), (143,74188),
      (144,74288), (145,74292), (146,74296), (147,74300), (148,74400), (149,74404), (150,74408), (151,74412), (152,74512), (153,74516), (154,74520), (155,74524), (156,74624), (157,74628), (158,74632), (159,74636),
      (160,75888), (161,75892), (162,75896), (163,75900), (164,76000), (165,76004), (166,76008), (167,76012), (168,76112), (169,76116), (170,76120), (171,76124), (172,76224), (173,76228), (174,76232), (175,76236),
      (176,76336), (177,76340), (178,76344), (179,76348), (180,76448), (181,76452), (182,76456), (183,76460), (184,76560), (185,76564), (186,76568), (187,76572), (188,76672), (189,76676), (190,76680), (191,76684),
      (192,77936), (193,77940), (194,77944), (195,77948), (196,78048), (197,78052), (198,78056), (199,78060), (200,78160), (201,78164), (202,78168), (203,78172), (204,78272), (205,78276), (206,78280), (207,78284),
      (208,78384), (209,78388), (210,78392), (211,78396), (212,78496), (213,78500), (214,78504), (215,78508), (216,78608), (217,78612), (218,78616), (219,78620), (220,78720), (221,78724), (222,78728), (223,78732),
      (224,79984), (225,79988), (226,79992), (227,79996), (228,80096), (229,80100), (230,80104), (231,80108), (232,80208), (233,80212), (234,80216), (235,80220), (236,80320), (237,80324), (238,80328), (239,80332),
      (240,80432), (241,80436), (242,80440), (243,80444), (244,80544), (245,80548), (246,80552), (247,80556), (248,80656), (249,80660), (250,80664), (251,80668), (252,80768), (253,80772), (254,80776), (255,80780)
    ],
  [
      (0,65584), (1,65588), (2,65592), (3,65596), (4,65696), (5,65700), (6,65704), (7,65708), (8,65808), (9,65812), (10,65816), (11,65820), (12,65920), (13,65924), (14,65928), (15,65932),
      (16,66160), (17,66164), (18,66168), (19,66172), (20,66272), (21,66276), (22,66280), (23,66284), (24,66384), (25,66388), (26,66392), (27,66396), (28,66496), (29,66500), (30,66504), (31,66508),
      (32,67632), (33,67636), (34,67640), (35,67644), (36,67744), (37,67748), (38,67752), (39,67756), (40,67856), (41,67860), (42,67864), (43,67868), (44,67968), (45,67972), (46,67976), (47,67980),
      (48,68208), (49,68212), (50,68216), (51,68220), (52,68320), (53,68324), (54,68328), (55,68332), (56,68432), (57,68436), (58,68440), (59,68444), (60,68544), (61,68548), (62,68552), (63,68556),
      (64,69680), (65,69684), (66,69688), (67,69692), (68,69792), (69,69796), (70,69800), (71,69804), (72,69904), (73,69908), (74,69912), (75,69916), (76,70016), (77,70020), (78,70024), (79,70028),
      (80,70256), (81,70260), (82,70264), (83,70268), (84,70368), (85,70372), (86,70376), (87,70380), (88,70480), (89,70484), (90,70488), (91,70492), (92,70592), (93,70596), (94,70600), (95,70604),
      (96,71728), (97,71732), (98,71736), (99,71740), (100,71840), (101,71844), (102,71848), (103,71852), (104,71952), (105,71956), (106,71960), (107,71964), (108,72064), (109,72068), (110,72072), (111,72076),
      (112,72304), (113,72308), (114,72312), (115,72316), (116,72416), (117,72420), (118,72424), (119,72428), (120,72528), (121,72532), (122,72536), (123,72540), (124,72640), (125,72644), (126,72648), (127,72652),
      (128,65648), (129,65652), (130,65656), (131,65660), (132,65760), (133,65764), (134,65768), (135,65772), (136,65872), (137,65876), (138,65880), (139,65884), (140,65984), (141,65988), (142,65992), (143,65996),
      (144,66096), (145,66100), (146,66104), (147,66108), (148,66208), (149,66212), (150,66216), (151,66220), (152,66320), (153,66324), (154,66328), (155,66332), (156,66432), (157,66436), (158,66440), (159,66444),
      (160,67696), (161,67700), (162,67704), (163,67708), (164,67808), (165,67812), (166,67816), (167,67820), (168,67920), (169,67924), (170,67928), (171,67932), (172,68032), (173,68036), (174,68040), (175,68044),
      (176,68144), (177,68148), (178,68152), (179,68156), (180,68256), (181,68260), (182,68264), (183,68268), (184,68368), (185,68372), (186,68376), (187,68380), (188,68480), (189,68484), (190,68488), (191,68492),
      (192,69744), (193,69748), (194,69752), (195,69756), (196,69856), (197,69860), (198,69864), (199,69868), (200,69968), (201,69972), (202,69976), (203,69980), (204,70080), (205,70084), (206,70088), (207,70092),
      (208,70192), (209,70196), (210,70200), (211,70204), (212,70304), (213,70308), (214,70312), (215,70316), (216,70416), (217,70420), (218,70424), (219,70428), (220,70528), (221,70532), (222,70536), (223,70540),
      (224,71792), (225,71796), (226,71800), (227,71804), (228,71904), (229,71908), (230,71912), (231,71916), (232,72016), (233,72020), (234,72024), (235,72028), (236,72128), (237,72132), (238,72136), (239,72140),
      (240,72240), (241,72244), (242,72248), (243,72252), (244,72352), (245,72356), (246,72360), (247,72364), (248,72464), (249,72468), (250,72472), (251,72476), (252,72576), (253,72580), (254,72584), (255,72588)
    ],
  [
      (0,32768), (1,40960), (2,36864), (3,45056), (4,32784), (5,40976), (6,36880), (7,45072), (8,32800), (9,40992), (10,36896), (11,45088), (12,32816), (13,41008), (14,36912), (15,45104),
      (16,32832), (17,41024), (18,36928), (19,45120), (20,32848), (21,41040), (22,36944), (23,45136), (24,32864), (25,41056), (26,36960), (27,45152), (28,32880), (29,41072), (30,36976), (31,45168),
      (32,32912), (33,41104), (34,37008), (35,45200), (36,32896), (37,41088), (38,36992), (39,45184), (40,32944), (41,41136), (42,37040), (43,45232), (44,32928), (45,41120), (46,37024), (47,45216),
      (48,32976), (49,41168), (50,37072), (51,45264), (52,32960), (53,41152), (54,37056), (55,45248), (56,33008), (57,41200), (58,37104), (59,45296), (60,32992), (61,41184), (62,37088), (63,45280),
      (64,33056), (65,41248), (66,37152), (67,45344), (68,33072), (69,41264), (70,37168), (71,45360), (72,33024), (73,41216), (74,37120), (75,45312), (76,33040), (77,41232), (78,37136), (79,45328),
      (80,33120), (81,41312), (82,37216), (83,45408), (84,33136), (85,41328), (86,37232), (87,45424), (88,33088), (89,41280), (90,37184), (91,45376), (92,33104), (93,41296), (94,37200), (95,45392),
      (96,33200), (97,41392), (98,37296), (99,45488), (100,33184), (101,41376), (102,37280), (103,45472), (104,33168), (105,41360), (106,37264), (107,45456), (108,33152), (109,41344), (110,37248), (111,45440),
      (112,33264), (113,41456), (114,37360), (115,45552), (116,33248), (117,41440), (118,37344), (119,45536), (120,33232), (121,41424), (122,37328), (123,45520), (124,33216), (125,41408), (126,37312), (127,45504),
      (128,33344), (129,41536), (130,37440), (131,45632), (132,33360), (133,41552), (134,37456), (135,45648), (136,33376), (137,41568), (138,37472), (139,45664), (140,33392), (141,41584), (142,37488), (143,45680),
      (144,33280), (145,41472), (146,37376), (147,45568), (148,33296), (149,41488), (150,37392), (151,45584), (152,33312), (153,41504), (154,37408), (155,45600), (156,33328), (157,41520), (158,37424), (159,45616),
      (160,33488), (161,41680), (162,37584), (163,45776), (164,33472), (165,41664), (166,37568), (167,45760), (168,33520), (169,41712), (170,37616), (171,45808), (172,33504), (173,41696), (174,37600), (175,45792),
      (176,33424), (177,41616), (178,37520), (179,45712), (180,33408), (181,41600), (182,37504), (183,45696), (184,33456), (185,41648), (186,37552), (187,45744), (188,33440), (189,41632), (190,37536), (191,45728),
      (192,33632), (193,41824), (194,37728), (195,45920), (196,33648), (197,41840), (198,37744), (199,45936), (200,33600), (201,41792), (202,37696), (203,45888), (204,33616), (205,41808), (206,37712), (207,45904),
      (208,33568), (209,41760), (210,37664), (211,45856), (212,33584), (213,41776), (214,37680), (215,45872), (216,33536), (217,41728), (218,37632), (219,45824), (220,33552), (221,41744), (222,37648), (223,45840),
      (224,33776), (225,41968), (226,37872), (227,46064), (228,33760), (229,41952), (230,37856), (231,46048), (232,33744), (233,41936), (234,37840), (235,46032), (236,33728), (237,41920), (238,37824), (239,46016),
      (240,33712), (241,41904), (242,37808), (243,46000), (244,33696), (245,41888), (246,37792), (247,45984), (248,33680), (249,41872), (250,37776), (251,45968), (252,33664), (253,41856), (254,37760), (255,45952),
      (256,33792), (257,41984), (258,37888), (259,46080), (260,33808), (261,42000), (262,37904), (263,46096), (264,33824), (265,42016), (266,37920), (267,46112), (268,33840), (269,42032), (270,37936), (271,46128),
      (272,33856), (273,42048), (274,37952), (275,46144), (276,33872), (277,42064), (278,37968), (279,46160), (280,33888), (281,42080), (282,37984), (283,46176), (284,33904), (285,42096), (286,38000), (287,46192),
      (288,33936), (289,42128), (290,38032), (291,46224), (292,33920), (293,42112), (294,38016), (295,46208), (296,33968), (297,42160), (298,38064), (299,46256), (300,33952), (301,42144), (302,38048), (303,46240),
      (304,34000), (305,42192), (306,38096), (307,46288), (308,33984), (309,42176), (310,38080), (311,46272), (312,34032), (313,42224), (314,38128), (315,46320), (316,34016), (317,42208), (318,38112), (319,46304),
      (320,34080), (321,42272), (322,38176), (323,46368), (324,34096), (325,42288), (326,38192), (327,46384), (328,34048), (329,42240), (330,38144), (331,46336), (332,34064), (333,42256), (334,38160), (335,46352),
      (336,34144), (337,42336), (338,38240), (339,46432), (340,34160), (341,42352), (342,38256), (343,46448), (344,34112), (345,42304), (346,38208), (347,46400), (348,34128), (349,42320), (350,38224), (351,46416),
      (352,34224), (353,42416), (354,38320), (355,46512), (356,34208), (357,42400), (358,38304), (359,46496), (360,34192), (361,42384), (362,38288), (363,46480), (364,34176), (365,42368), (366,38272), (367,46464),
      (368,34288), (369,42480), (370,38384), (371,46576), (372,34272), (373,42464), (374,38368), (375,46560), (376,34256), (377,42448), (378,38352), (379,46544), (380,34240), (381,42432), (382,38336), (383,46528),
      (384,34368), (385,42560), (386,38464), (387,46656), (388,34384), (389,42576), (390,38480), (391,46672), (392,34400), (393,42592), (394,38496), (395,46688), (396,34416), (397,42608), (398,38512), (399,46704),
      (400,34304), (401,42496), (402,38400), (403,46592), (404,34320), (405,42512), (406,38416), (407,46608), (408,34336), (409,42528), (410,38432), (411,46624), (412,34352), (413,42544), (414,38448), (415,46640),
      (416,34512), (417,42704), (418,38608), (419,46800), (420,34496), (421,42688), (422,38592), (423,46784), (424,34544), (425,42736), (426,38640), (427,46832), (428,34528), (429,42720), (430,38624), (431,46816),
      (432,34448), (433,42640), (434,38544), (435,46736), (436,34432), (437,42624), (438,38528), (439,46720), (440,34480), (441,42672), (442,38576), (443,46768), (444,34464), (445,42656), (446,38560), (447,46752),
      (448,34656), (449,42848), (450,38752), (451,46944), (452,34672), (453,42864), (454,38768), (455,46960), (456,34624), (457,42816), (458,38720), (459,46912), (460,34640), (461,42832), (462,38736), (463,46928),
      (464,34592), (465,42784), (466,38688), (467,46880), (468,34608), (469,42800), (470,38704), (471,46896), (472,34560), (473,42752), (474,38656), (475,46848), (476,34576), (477,42768), (478,38672), (479,46864),
      (480,34800), (481,42992), (482,38896), (483,47088), (484,34784), (485,42976), (486,38880), (487,47072), (488,34768), (489,42960), (490,38864), (491,47056), (492,34752), (493,42944), (494,38848), (495,47040),
      (496,34736), (497,42928), (498,38832), (499,47024), (500,34720), (501,42912), (502,38816), (503,47008), (504,34704), (505,42896), (506,38800), (507,46992), (508,34688), (509,42880), (510,38784), (511,46976),
      (512,34816), (513,43008), (514,38912), (515,47104), (516,34832), (517,43024), (518,38928), (519,47120), (520,34848), (521,43040), (522,38944), (523,47136), (524,34864), (525,43056), (526,38960), (527,47152),
      (528,34880), (529,43072), (530,38976), (531,47168), (532,34896), (533,43088), (534,38992), (535,47184), (536,34912), (537,43104), (538,39008), (539,47200), (540,34928), (541,43120), (542,39024), (543,47216),
      (544,34960), (545,43152), (546,39056), (547,47248), (548,34944), (549,43136), (550,39040), (551,47232), (552,34992), (553,43184), (554,39088), (555,47280), (556,34976), (557,43168), (558,39072), (559,47264),
      (560,35024), (561,43216), (562,39120), (563,47312), (564,35008), (565,43200), (566,39104), (567,47296), (568,35056), (569,43248), (570,39152), (571,47344), (572,35040), (573,43232), (574,39136), (575,47328),
      (576,35104), (577,43296), (578,39200), (579,47392), (580,35120), (581,43312), (582,39216), (583,47408), (584,35072), (585,43264), (586,39168), (587,47360), (588,35088), (589,43280), (590,39184), (591,47376),
      (592,35168), (593,43360), (594,39264), (595,47456), (596,35184), (597,43376), (598,39280), (599,47472), (600,35136), (601,43328), (602,39232), (603,47424), (604,35152), (605,43344), (606,39248), (607,47440),
      (608,35248), (609,43440), (610,39344), (611,47536), (612,35232), (613,43424), (614,39328), (615,47520), (616,35216), (617,43408), (618,39312), (619,47504), (620,35200), (621,43392), (622,39296), (623,47488),
      (624,35312), (625,43504), (626,39408), (627,47600), (628,35296), (629,43488), (630,39392), (631,47584), (632,35280), (633,43472), (634,39376), (635,47568), (636,35264), (637,43456), (638,39360), (639,47552),
      (640,35392), (641,43584), (642,39488), (643,47680), (644,35408), (645,43600), (646,39504), (647,47696), (648,35424), (649,43616), (650,39520), (651,47712), (652,35440), (653,43632), (654,39536), (655,47728),
      (656,35328), (657,43520), (658,39424), (659,47616), (660,35344), (661,43536), (662,39440), (663,47632), (664,35360), (665,43552), (666,39456), (667,47648), (668,35376), (669,43568), (670,39472), (671,47664),
      (672,35536), (673,43728), (674,39632), (675,47824), (676,35520), (677,43712), (678,39616), (679,47808), (680,35568), (681,43760), (682,39664), (683,47856), (684,35552), (685,43744), (686,39648), (687,47840),
      (688,35472), (689,43664), (690,39568), (691,47760), (692,35456), (693,43648), (694,39552), (695,47744), (696,35504), (697,43696), (698,39600), (699,47792), (700,35488), (701,43680), (702,39584), (703,47776),
      (704,35680), (705,43872), (706,39776), (707,47968), (708,35696), (709,43888), (710,39792), (711,47984), (712,35648), (713,43840), (714,39744), (715,47936), (716,35664), (717,43856), (718,39760), (719,47952),
      (720,35616), (721,43808), (722,39712), (723,47904), (724,35632), (725,43824), (726,39728), (727,47920), (728,35584), (729,43776), (730,39680), (731,47872), (732,35600), (733,43792), (734,39696), (735,47888),
      (736,35824), (737,44016), (738,39920), (739,48112), (740,35808), (741,44000), (742,39904), (743,48096), (744,35792), (745,43984), (746,39888), (747,48080), (748,35776), (749,43968), (750,39872), (751,48064),
      (752,35760), (753,43952), (754,39856), (755,48048), (756,35744), (757,43936), (758,39840), (759,48032), (760,35728), (761,43920), (762,39824), (763,48016), (764,35712), (765,43904), (766,39808), (767,48000),
      (768,35840), (769,44032), (770,39936), (771,48128), (772,35856), (773,44048), (774,39952), (775,48144), (776,35872), (777,44064), (778,39968), (779,48160), (780,35888), (781,44080), (782,39984), (783,48176),
      (784,35904), (785,44096), (786,40000), (787,48192), (788,35920), (789,44112), (790,40016), (791,48208), (792,35936), (793,44128), (794,40032), (795,48224), (796,35952), (797,44144), (798,40048), (799,48240),
      (800,35984), (801,44176), (802,40080), (803,48272), (804,35968), (805,44160), (806,40064), (807,48256), (808,36016), (809,44208), (810,40112), (811,48304), (812,36000), (813,44192), (814,40096), (815,48288),
      (816,36048), (817,44240), (818,40144), (819,48336), (820,36032), (821,44224), (822,40128), (823,48320), (824,36080), (825,44272), (826,40176), (827,48368), (828,36064), (829,44256), (830,40160), (831,48352),
      (832,36128), (833,44320), (834,40224), (835,48416), (836,36144), (837,44336), (838,40240), (839,48432), (840,36096), (841,44288), (842,40192), (843,48384), (844,36112), (845,44304), (846,40208), (847,48400),
      (848,36192), (849,44384), (850,40288), (851,48480), (852,36208), (853,44400), (854,40304), (855,48496), (856,36160), (857,44352), (858,40256), (859,48448), (860,36176), (861,44368), (862,40272), (863,48464),
      (864,36272), (865,44464), (866,40368), (867,48560), (868,36256), (869,44448), (870,40352), (871,48544), (872,36240), (873,44432), (874,40336), (875,48528), (876,36224), (877,44416), (878,40320), (879,48512),
      (880,36336), (881,44528), (882,40432), (883,48624), (884,36320), (885,44512), (886,40416), (887,48608), (888,36304), (889,44496), (890,40400), (891,48592), (892,36288), (893,44480), (894,40384), (895,48576),
      (896,36416), (897,44608), (898,40512), (899,48704), (900,36432), (901,44624), (902,40528), (903,48720), (904,36448), (905,44640), (906,40544), (907,48736), (908,36464), (909,44656), (910,40560), (911,48752),
      (912,36352), (913,44544), (914,40448), (915,48640), (916,36368), (917,44560), (918,40464), (919,48656), (920,36384), (921,44576), (922,40480), (923,48672), (924,36400), (925,44592), (926,40496), (927,48688),
      (928,36560), (929,44752), (930,40656), (931,48848), (932,36544), (933,44736), (934,40640), (935,48832), (936,36592), (937,44784), (938,40688), (939,48880), (940,36576), (941,44768), (942,40672), (943,48864),
      (944,36496), (945,44688), (946,40592), (947,48784), (948,36480), (949,44672), (950,40576), (951,48768), (952,36528), (953,44720), (954,40624), (955,48816), (956,36512), (957,44704), (958,40608), (959,48800),
      (960,36704), (961,44896), (962,40800), (963,48992), (964,36720), (965,44912), (966,40816), (967,49008), (968,36672), (969,44864), (970,40768), (971,48960), (972,36688), (973,44880), (974,40784), (975,48976),
      (976,36640), (977,44832), (978,40736), (979,48928), (980,36656), (981,44848), (982,40752), (983,48944), (984,36608), (985,44800), (986,40704), (987,48896), (988,36624), (989,44816), (990,40720), (991,48912),
      (992,36848), (993,45040), (994,40944), (995,49136), (996,36832), (997,45024), (998,40928), (999,49120), (1000,36816), (1001,45008), (1002,40912), (1003,49104), (1004,36800), (1005,44992), (1006,40896), (1007,49088),
      (1008,36784), (1009,44976), (1010,40880), (1011,49072), (1012,36768), (1013,44960), (1014,40864), (1015,49056), (1016,36752), (1017,44944), (1018,40848), (1019,49040), (1020,36736), (1021,44928), (1022,40832), (1023,49024)
    ],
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
      (0,49216), (1,49220), (2,49224), (3,49228), (4,49360), (5,49364), (6,49368), (7,49372), (8,49504), (9,49508), (10,49512), (11,49516), (12,49648), (13,49652), (14,49656), (15,49660),
      (16,49664), (17,49668), (18,49672), (19,49676), (20,49808), (21,49812), (22,49816), (23,49820), (24,49952), (25,49956), (26,49960), (27,49964), (28,50096), (29,50100), (30,50104), (31,50108),
      (32,51264), (33,51268), (34,51272), (35,51276), (36,51408), (37,51412), (38,51416), (39,51420), (40,51552), (41,51556), (42,51560), (43,51564), (44,51696), (45,51700), (46,51704), (47,51708),
      (48,51712), (49,51716), (50,51720), (51,51724), (52,51856), (53,51860), (54,51864), (55,51868), (56,52000), (57,52004), (58,52008), (59,52012), (60,52144), (61,52148), (62,52152), (63,52156),
      (64,49232), (65,49236), (66,49240), (67,49244), (68,49344), (69,49348), (70,49352), (71,49356), (72,49520), (73,49524), (74,49528), (75,49532), (76,49632), (77,49636), (78,49640), (79,49644),
      (80,49680), (81,49684), (82,49688), (83,49692), (84,49792), (85,49796), (86,49800), (87,49804), (88,49968), (89,49972), (90,49976), (91,49980), (92,50080), (93,50084), (94,50088), (95,50092),
      (96,51280), (97,51284), (98,51288), (99,51292), (100,51392), (101,51396), (102,51400), (103,51404), (104,51568), (105,51572), (106,51576), (107,51580), (108,51680), (109,51684), (110,51688), (111,51692),
      (112,51728), (113,51732), (114,51736), (115,51740), (116,51840), (117,51844), (118,51848), (119,51852), (120,52016), (121,52020), (122,52024), (123,52028), (124,52128), (125,52132), (126,52136), (127,52140),
      (128,49248), (129,49252), (130,49256), (131,49260), (132,49392), (133,49396), (134,49400), (135,49404), (136,49472), (137,49476), (138,49480), (139,49484), (140,49616), (141,49620), (142,49624), (143,49628),
      (144,49696), (145,49700), (146,49704), (147,49708), (148,49840), (149,49844), (150,49848), (151,49852), (152,49920), (153,49924), (154,49928), (155,49932), (156,50064), (157,50068), (158,50072), (159,50076),
      (160,51296), (161,51300), (162,51304), (163,51308), (164,51440), (165,51444), (166,51448), (167,51452), (168,51520), (169,51524), (170,51528), (171,51532), (172,51664), (173,51668), (174,51672), (175,51676),
      (176,51744), (177,51748), (178,51752), (179,51756), (180,51888), (181,51892), (182,51896), (183,51900), (184,51968), (185,51972), (186,51976), (187,51980), (188,52112), (189,52116), (190,52120), (191,52124),
      (192,49264), (193,49268), (194,49272), (195,49276), (196,49376), (197,49380), (198,49384), (199,49388), (200,49488), (201,49492), (202,49496), (203,49500), (204,49600), (205,49604), (206,49608), (207,49612),
      (208,49712), (209,49716), (210,49720), (211,49724), (212,49824), (213,49828), (214,49832), (215,49836), (216,49936), (217,49940), (218,49944), (219,49948), (220,50048), (221,50052), (222,50056), (223,50060),
      (224,51312), (225,51316), (226,51320), (227,51324), (228,51424), (229,51428), (230,51432), (231,51436), (232,51536), (233,51540), (234,51544), (235,51548), (236,51648), (237,51652), (238,51656), (239,51660),
      (240,51760), (241,51764), (242,51768), (243,51772), (244,51872), (245,51876), (246,51880), (247,51884), (248,51984), (249,51988), (250,51992), (251,51996), (252,52096), (253,52100), (254,52104), (255,52108)
    ],
  [
      (0,0), (1,16), (2,32), (3,48), (4,64), (5,80), (6,96), (7,112), (8,144), (9,128), (10,176), (11,160), (12,208), (13,192), (14,240), (15,224),
      (16,288), (17,304), (18,256), (19,272), (20,352), (21,368), (22,320), (23,336), (24,432), (25,416), (26,400), (27,384), (28,496), (29,480), (30,464), (31,448),
      (32,576), (33,592), (34,608), (35,624), (36,512), (37,528), (38,544), (39,560), (40,720), (41,704), (42,752), (43,736), (44,656), (45,640), (46,688), (47,672),
      (48,864), (49,880), (50,832), (51,848), (52,800), (53,816), (54,768), (55,784), (56,1008), (57,992), (58,976), (59,960), (60,944), (61,928), (62,912), (63,896),
      (64,1024), (65,1040), (66,1056), (67,1072), (68,1088), (69,1104), (70,1120), (71,1136), (72,1168), (73,1152), (74,1200), (75,1184), (76,1232), (77,1216), (78,1264), (79,1248),
      (80,1312), (81,1328), (82,1280), (83,1296), (84,1376), (85,1392), (86,1344), (87,1360), (88,1456), (89,1440), (90,1424), (91,1408), (92,1520), (93,1504), (94,1488), (95,1472),
      (96,1600), (97,1616), (98,1632), (99,1648), (100,1536), (101,1552), (102,1568), (103,1584), (104,1744), (105,1728), (106,1776), (107,1760), (108,1680), (109,1664), (110,1712), (111,1696),
      (112,1888), (113,1904), (114,1856), (115,1872), (116,1824), (117,1840), (118,1792), (119,1808), (120,2032), (121,2016), (122,2000), (123,1984), (124,1968), (125,1952), (126,1936), (127,1920),
      (128,2048), (129,2064), (130,2080), (131,2096), (132,2112), (133,2128), (134,2144), (135,2160), (136,2192), (137,2176), (138,2224), (139,2208), (140,2256), (141,2240), (142,2288), (143,2272),
      (144,2336), (145,2352), (146,2304), (147,2320), (148,2400), (149,2416), (150,2368), (151,2384), (152,2480), (153,2464), (154,2448), (155,2432), (156,2544), (157,2528), (158,2512), (159,2496),
      (160,2624), (161,2640), (162,2656), (163,2672), (164,2560), (165,2576), (166,2592), (167,2608), (168,2768), (169,2752), (170,2800), (171,2784), (172,2704), (173,2688), (174,2736), (175,2720),
      (176,2912), (177,2928), (178,2880), (179,2896), (180,2848), (181,2864), (182,2816), (183,2832), (184,3056), (185,3040), (186,3024), (187,3008), (188,2992), (189,2976), (190,2960), (191,2944),
      (192,3072), (193,3088), (194,3104), (195,3120), (196,3136), (197,3152), (198,3168), (199,3184), (200,3216), (201,3200), (202,3248), (203,3232), (204,3280), (205,3264), (206,3312), (207,3296),
      (208,3360), (209,3376), (210,3328), (211,3344), (212,3424), (213,3440), (214,3392), (215,3408), (216,3504), (217,3488), (218,3472), (219,3456), (220,3568), (221,3552), (222,3536), (223,3520),
      (224,3648), (225,3664), (226,3680), (227,3696), (228,3584), (229,3600), (230,3616), (231,3632), (232,3792), (233,3776), (234,3824), (235,3808), (236,3728), (237,3712), (238,3760), (239,3744),
      (240,3936), (241,3952), (242,3904), (243,3920), (244,3872), (245,3888), (246,3840), (247,3856), (248,4080), (249,4064), (250,4048), (251,4032), (252,4016), (253,4000), (254,3984), (255,3968)
    ]
]
private noncomputable def pureDag : SymDag := #[
  SymDagNode.var (PtxSem.Symbolic.Var.accessPart),
  SymDagNode.const 0,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 0 1,
  SymDagNode.var (PtxSem.Symbolic.Var.tid),
  SymDagNode.const 3,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 3 4,
  SymDagNode.const 504,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 5 6,
  SymDagNode.const 56,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 3 8,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 7 9,
  SymDagNode.const 7680,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 5 11,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 10 12,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 13 13,
  SymDagNode.const 65536,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 15,
  SymDagNode.const 1,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 0 17,
  SymDagNode.const 73728,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 19,
  SymDagNode.const 2,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w64 }) 0 21,
  SymDagNode.const 69632,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 23,
  SymDagNode.const 77824,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 25,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 22 24 26,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 18 20 27,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 2 16 28,
  SymDagNode.const 5,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 3 30,
  SymDagNode.const 3072,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 31 32,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 3 3,
  SymDagNode.const 6,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 34 35,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 33 36,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 34 8,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 3 21,
  SymDagNode.const 32,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 39 40,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 38 41,
  SymDagNode.const 4,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shl { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 3 43,
  SymDagNode.const 448,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 44 45,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 42 46,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 37 47,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 48 48,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 19 49,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 3 43,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 51 1,
  SymDagNode.const 16,
  SymDagNode.const 4294967280,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 52 53 54,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 50 55,
  SymDagNode.const 8,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 3 57,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 58 1,
  SymDagNode.const 4294967264,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 59 40 60,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 50 61,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 62 55,
  SymDagNode.const 4294959104,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 62 64,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 65 55,
  SymDagNode.const 32768,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 67,
  SymDagNode.const 40960,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 69,
  SymDagNode.const 36864,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 71,
  SymDagNode.const 45056,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 14 73,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 22 72 74,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 18 70 75,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 2 68 76,
  SymDagNode.const 1024,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 31 78,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 79 36,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.shr { basic := PtxSem.Semantics.Basic.u, width := PtxSem.Semantics.Width.w32 }) 3 4,
  SymDagNode.const 24,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 81 82,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 46 83,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.xor)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 84 38,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.or)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 80 85,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 86 86,
  SymDagNode.const 49152,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 87 88,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.and)   { basic := PtxSem.Semantics.Basic.b, width := PtxSem.Semantics.Width.w32 }) 3 53,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.setp   (PtxSem.Semantics.Cmp.eq)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 90 1,
  SymDagNode.const 64,
  SymDagNode.const 4294967232,
  SymDagNode.app3 (PtxSem.Symbolic.Fn3.selp) 91 92 93,
  SymDagNode.app2 (PtxSem.Symbolic.Fn2.ibin   (PtxSem.Semantics.IBin.add)   { basic := PtxSem.Semantics.Basic.s, width := PtxSem.Semantics.Width.w32 }) 89 94
]
private noncomputable def dagGroupsTable : List (Nat × List (Nat × Nat × Nat)) := [(0, [(0,29,0), (83,77,6)]), (42, [(42,49,1), (44,56,2), (46,62,3), (48,63,4), (65,66,5), (116,87,7), (118,95,8)])]
private noncomputable def pureRepsTable : List (Nat × Nat) := []
private noncomputable def pureTable : List (Option (ℤ × Nat)) := [some (0,0), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (73728,1), some (74752,1), some (0,2), some (1024,2), some (0,3), some (1024,3), some (0,4), some (1024,4), none, none, none, none, none, none, none, none, none, some (65536,1), some (66560,1), some (4294959104,2), some (4294960128,2), some (4294959104,3), some (4294960128,3), some (0,5), some (1024,5), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (0,6), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, some (49152,7), some (50176,7), some (0,8), some (1024,8), some (53248,7), some (54272,7), some (4096,8), some (5120,8), some (57344,7), some (58368,7), some (8192,8), some (9216,8), some (61440,7), some (62464,7), some (12288,8), some (13312,8), some (65536,7), some (66560,7), some (16384,8), some (17408,8), some (69632,7), some (70656,7), some (20480,8), some (21504,8), some (73728,7), some (74752,7), some (24576,8), some (25600,8), some (77824,7), some (78848,7), some (28672,8), some (29696,8), none, none, none, none, none, none, none, none]
private noncomputable def modRepsTable : List (Nat × ℤ × Nat × Nat) := [(4096,0,1,9), (4096,0,58,9)]
private noncomputable def modTable : List (List (Nat × Nat)) := [[], [(4096,9)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4096,9)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
private noncomputable def disjModeTable : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat × ℤ) := [
  (1, 0, 4, 16, 0, 4, 16, 0),
  (4096, 9, 1, 16, 9, 1, 16, 0),
  (1, 1, 1, 4, 1, 1, 4, 0),
  (0, 1, 1, 4, 1, 1, 4, 1024),
  (0, 1, 1, 4, 2, 1, 4, 4294893568),
  (0, 1, 1, 4, 2, 1, 4, 4294894592),
  (0, 1, 1, 4, 3, 1, 4, 4294893568),
  (0, 1, 1, 4, 3, 1, 4, 4294894592),
  (0, 1, 1, 4, 4, 1, 4, 4294893568),
  (0, 1, 1, 4, 4, 1, 4, 4294894592),
  (0, 1, 1, 4, 2, 1, 4, 4294892544),
  (0, 1, 1, 4, 3, 1, 4, 4294892544),
  (0, 1, 1, 4, 4, 1, 4, 4294892544),
  (1, 2, 1, 4, 2, 1, 4, 0),
  (0, 2, 1, 4, 2, 1, 4, 1024),
  (0, 2, 1, 4, 3, 1, 4, 0),
  (0, 2, 1, 4, 3, 1, 4, 1024),
  (0, 2, 1, 4, 4, 1, 4, 0),
  (0, 2, 1, 4, 4, 1, 4, 1024),
  (0, 2, 1, 4, 3, 1, 4, 4294966272),
  (0, 2, 1, 4, 4, 1, 4, 4294966272),
  (1, 3, 1, 4, 3, 1, 4, 0),
  (0, 3, 1, 4, 3, 1, 4, 1024),
  (0, 3, 1, 4, 4, 1, 4, 0),
  (0, 3, 1, 4, 4, 1, 4, 1024),
  (0, 3, 1, 4, 4, 1, 4, 4294966272),
  (1, 4, 1, 4, 4, 1, 4, 0),
  (0, 4, 1, 4, 4, 1, 4, 1024),
  (0, 1, 1, 4, 5, 1, 4, 4294901760),
  (0, 1, 1, 4, 5, 1, 4, 4294902784),
  (0, 1, 1, 4, 5, 1, 4, 4294900736),
  (0, 2, 1, 4, 5, 1, 4, 8192),
  (0, 2, 1, 4, 5, 1, 4, 9216),
  (0, 2, 1, 4, 5, 1, 4, 7168),
  (0, 3, 1, 4, 5, 1, 4, 8192),
  (0, 3, 1, 4, 5, 1, 4, 9216),
  (0, 3, 1, 4, 5, 1, 4, 7168),
  (1, 5, 1, 4, 5, 1, 4, 0),
  (0, 5, 1, 4, 5, 1, 4, 1024),
  (1, 6, 4, 16, 6, 4, 16, 0),
  (1, 7, 1, 4, 7, 1, 4, 0),
  (0, 7, 1, 4, 7, 1, 4, 1024),
  (0, 7, 1, 4, 8, 1, 4, 4294918144),
  (0, 7, 1, 4, 8, 1, 4, 4294919168),
  (0, 7, 1, 4, 8, 1, 4, 4294917120),
  (1, 8, 1, 4, 8, 1, 4, 0),
  (0, 8, 1, 4, 8, 1, 4, 1024)
]

private noncomputable def nr0 : NestedPairRule := .sameOuter (.viaOuterToLead 1) (.viaOuterToLead 1) (.pureTidSelf)
private noncomputable def nr1 : NestedPairRule := .intervalDisj
private noncomputable def nr2 : NestedPairRule := .sameOuter (.viaOuterToLead 1) (.viaLeadOnly) (.outerBar true 1)
private noncomputable def nr3 : NestedPairRule := .sameOuter (.viaOuterToLead 1) (.viaCp1ToLead 0) (.outerBar true 1)
private noncomputable def nr4 : NestedPairRule := .sameOuter (.viaCp0ToLead 0) (.viaCp0ToLead 0) (.splitTid (.pureTidMod 4096) (.selfPartDisj))
private noncomputable def nr5 : NestedPairRule := .sameOuter (.viaCp0ToLead 0) (.viaLeadOnly) (.outerToInnerBar true true 0)
private noncomputable def nr6 : NestedPairRule := .sameOuter (.viaCp0ToLead 0) (.viaCp1ToLead 0) (.outerToInnerBar true true 0)
private noncomputable def nr7 : NestedPairRule := .sameOuter (.viaCp0ToLead 0) (.viaLeadOnly) (.cp0ToOuterBar true 0 3)
private noncomputable def nr8 : NestedPairRule := .readOnly
private noncomputable def nr9 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaCp1ToLead 0) (.outerToInnerBar true false 0)
private noncomputable def nr10 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.outerToInnerBar true false 0)
private noncomputable def nr11 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.outerBar true 3)
private noncomputable def nr12 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaCp1ToLead 0) (.sameInner (.syncViaBar 0) (.cpD1ViaBar 0 0) (.parityIvDisj))
private noncomputable def nr13 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.sameInner (.syncViaBar 0) (.syncViaBar 0) (.pureTidSelf))
private noncomputable def nr14 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.sameInner (.syncViaBar 0) (.syncViaBar 0) (.pureTidAll))
private noncomputable def nr15 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.sameInner (.syncViaBar 0) (.syncViaBar 0) (.bar true 1))
private noncomputable def nr16 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaCp1ToLead 0) (.sameInner (.syncViaBar 0) (.cpD1ViaBar 0 0) (.bar true 1))
private noncomputable def nr17 : NestedPairRule := .sameOuter (.viaCp1ToLead 0) (.viaCp1ToLead 0) (.sameInner (.cpD1ViaBar 0 0) (.cpD1ViaBar 0 0) (.splitTid (.pureTidMod 4096) (.selfPartDisj)))
private noncomputable def nr18 : NestedPairRule := .sameOuter (.viaCp1ToLead 0) (.viaLeadOnly) (.sameInner (.cpD1ViaBar 0 0) (.syncViaBar 0) (.parityIvDisj))
private noncomputable def nr19 : NestedPairRule := .sameOuter (.viaCp1ToLead 0) (.viaCp1ToLead 0) (.sameInner (.cpD1ViaBar 0 0) (.cpD1ViaBar 0 0) (.parityIvDisj))
private noncomputable def nr20 : NestedPairRule := .sameOuter (.viaCp1ToLead 0) (.viaLeadOnly) (.cp1ToOuterBar true 0 3)
private noncomputable def nr21 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaCp1ToLead 0) (.sameInner (.syncViaBar 0) (.cpD1ViaBar 0 0) (.bar true 2))
private noncomputable def nr22 : NestedPairRule := .sameOuter (.viaCp1ToLead 0) (.viaCp1ToLead 0) (.sameInner (.cpD1ViaBar 0 0) (.cpD1ViaBar 0 0) (.pureTidSelf))
private noncomputable def nr23 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.pureTidSelf)
private noncomputable def nr24 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.pureTidAll)
private noncomputable def nr25 : NestedPairRule := .sameOuter (.viaLeadOnly) (.viaLeadOnly) (.outerBar true 4)
private noncomputable def expandRle (rs : List (Nat × NestedPairRule)) : List NestedPairRule :=
  rs.foldr (fun (n, x) acc => List.replicate n x ++ acc) []
private noncomputable def prRow_0 : List NestedPairRule := expandRle [(1, nr0), (1, nr1), (16, nr2), (24, nr1), (8, nr2), (8, nr1), (1, nr3), (10, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (3, nr1), (2, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (2, nr1), (2, nr2), (18, nr1), (16, nr2), (4, nr1), (4, nr2)]
private noncomputable def prRow_1 : List NestedPairRule := expandRle [(1, nr4), (16, nr1), (24, nr5), (8, nr1), (8, nr5), (1, nr6), (10, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (1, nr6), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (2, nr1), (2, nr5), (16, nr7), (16, nr1), (4, nr7), (4, nr1)]
private noncomputable def prRow_2 : List NestedPairRule := expandRle [(40, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_3 : List NestedPairRule := expandRle [(39, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_4 : List NestedPairRule := expandRle [(38, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_5 : List NestedPairRule := expandRle [(37, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_6 : List NestedPairRule := expandRle [(36, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_7 : List NestedPairRule := expandRle [(35, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_8 : List NestedPairRule := expandRle [(34, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_9 : List NestedPairRule := expandRle [(33, nr8), (8, nr1), (8, nr8), (1, nr9), (8, nr10), (16, nr8), (1, nr1), (32, nr8), (16, nr1), (8, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_10 : List NestedPairRule := expandRle [(32, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_11 : List NestedPairRule := expandRle [(31, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_12 : List NestedPairRule := expandRle [(30, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_13 : List NestedPairRule := expandRle [(29, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_14 : List NestedPairRule := expandRle [(28, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_15 : List NestedPairRule := expandRle [(27, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_16 : List NestedPairRule := expandRle [(26, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_17 : List NestedPairRule := expandRle [(25, nr8), (8, nr10), (8, nr8), (1, nr9), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (24, nr1), (8, nr11), (8, nr8)]
private noncomputable def prRow_18 : List NestedPairRule := expandRle [(24, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_19 : List NestedPairRule := expandRle [(23, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_20 : List NestedPairRule := expandRle [(22, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_21 : List NestedPairRule := expandRle [(21, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_22 : List NestedPairRule := expandRle [(20, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_23 : List NestedPairRule := expandRle [(19, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_24 : List NestedPairRule := expandRle [(18, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_25 : List NestedPairRule := expandRle [(17, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_26 : List NestedPairRule := expandRle [(16, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_27 : List NestedPairRule := expandRle [(15, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_28 : List NestedPairRule := expandRle [(14, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_29 : List NestedPairRule := expandRle [(13, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_30 : List NestedPairRule := expandRle [(12, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_31 : List NestedPairRule := expandRle [(11, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_32 : List NestedPairRule := expandRle [(10, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_33 : List NestedPairRule := expandRle [(9, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_34 : List NestedPairRule := expandRle [(8, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_35 : List NestedPairRule := expandRle [(7, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_36 : List NestedPairRule := expandRle [(6, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_37 : List NestedPairRule := expandRle [(5, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_38 : List NestedPairRule := expandRle [(4, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_39 : List NestedPairRule := expandRle [(3, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_40 : List NestedPairRule := expandRle [(2, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_41 : List NestedPairRule := expandRle [(1, nr8), (8, nr1), (8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr1), (32, nr8), (8, nr1), (8, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_42 : List NestedPairRule := expandRle [(1, nr13), (7, nr14), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_43 : List NestedPairRule := expandRle [(1, nr13), (6, nr14), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_44 : List NestedPairRule := expandRle [(1, nr13), (5, nr14), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_45 : List NestedPairRule := expandRle [(1, nr13), (4, nr14), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_46 : List NestedPairRule := expandRle [(1, nr13), (3, nr14), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_47 : List NestedPairRule := expandRle [(1, nr13), (2, nr14), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_48 : List NestedPairRule := expandRle [(1, nr13), (1, nr14), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_49 : List NestedPairRule := expandRle [(1, nr13), (8, nr1), (1, nr12), (8, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (59, nr1), (8, nr11), (6, nr1), (2, nr11)]
private noncomputable def prRow_50 : List NestedPairRule := expandRle [(8, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_51 : List NestedPairRule := expandRle [(7, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_52 : List NestedPairRule := expandRle [(6, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_53 : List NestedPairRule := expandRle [(5, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_54 : List NestedPairRule := expandRle [(4, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_55 : List NestedPairRule := expandRle [(3, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_56 : List NestedPairRule := expandRle [(2, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_57 : List NestedPairRule := expandRle [(1, nr8), (1, nr12), (8, nr1), (16, nr8), (1, nr16), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_58 : List NestedPairRule := expandRle [(1, nr17), (24, nr18), (1, nr19), (32, nr18), (40, nr20)]
private noncomputable def prRow_59 : List NestedPairRule := expandRle [(1, nr13), (7, nr14), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_60 : List NestedPairRule := expandRle [(1, nr13), (6, nr14), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_61 : List NestedPairRule := expandRle [(1, nr13), (5, nr14), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_62 : List NestedPairRule := expandRle [(1, nr13), (4, nr14), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_63 : List NestedPairRule := expandRle [(1, nr13), (3, nr14), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_64 : List NestedPairRule := expandRle [(1, nr13), (2, nr14), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_65 : List NestedPairRule := expandRle [(1, nr13), (1, nr14), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_66 : List NestedPairRule := expandRle [(1, nr13), (17, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (2, nr1), (2, nr15), (18, nr1), (8, nr11), (12, nr1), (2, nr11), (2, nr1)]
private noncomputable def prRow_67 : List NestedPairRule := expandRle [(16, nr8), (1, nr1), (32, nr8), (24, nr1), (4, nr11), (4, nr1), (8, nr8)]
private noncomputable def prRow_68 : List NestedPairRule := expandRle [(15, nr8), (1, nr1), (32, nr8), (24, nr1), (4, nr11), (4, nr1), (8, nr8)]
private noncomputable def prRow_69 : List NestedPairRule := expandRle [(14, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_70 : List NestedPairRule := expandRle [(13, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_71 : List NestedPairRule := expandRle [(12, nr8), (1, nr1), (32, nr8), (24, nr1), (4, nr11), (4, nr1), (8, nr8)]
private noncomputable def prRow_72 : List NestedPairRule := expandRle [(11, nr8), (1, nr1), (32, nr8), (24, nr1), (4, nr11), (4, nr1), (8, nr8)]
private noncomputable def prRow_73 : List NestedPairRule := expandRle [(10, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_74 : List NestedPairRule := expandRle [(9, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_75 : List NestedPairRule := expandRle [(8, nr8), (1, nr1), (32, nr8), (28, nr1), (4, nr11), (8, nr8)]
private noncomputable def prRow_76 : List NestedPairRule := expandRle [(7, nr8), (1, nr1), (32, nr8), (28, nr1), (4, nr11), (8, nr8)]
private noncomputable def prRow_77 : List NestedPairRule := expandRle [(6, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_78 : List NestedPairRule := expandRle [(5, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_79 : List NestedPairRule := expandRle [(4, nr8), (1, nr1), (32, nr8), (28, nr1), (4, nr11), (8, nr8)]
private noncomputable def prRow_80 : List NestedPairRule := expandRle [(3, nr8), (1, nr1), (32, nr8), (28, nr1), (4, nr11), (8, nr8)]
private noncomputable def prRow_81 : List NestedPairRule := expandRle [(2, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_82 : List NestedPairRule := expandRle [(1, nr8), (1, nr21), (32, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_83 : List NestedPairRule := expandRle [(1, nr22), (72, nr1)]
private noncomputable def prRow_84 : List NestedPairRule := expandRle [(32, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_85 : List NestedPairRule := expandRle [(31, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_86 : List NestedPairRule := expandRle [(30, nr8), (4, nr11), (28, nr1), (8, nr8)]
private noncomputable def prRow_87 : List NestedPairRule := expandRle [(29, nr8), (8, nr1), (4, nr11), (20, nr1), (8, nr8)]
private noncomputable def prRow_88 : List NestedPairRule := expandRle [(28, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_89 : List NestedPairRule := expandRle [(27, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_90 : List NestedPairRule := expandRle [(26, nr8), (4, nr11), (28, nr1), (8, nr8)]
private noncomputable def prRow_91 : List NestedPairRule := expandRle [(25, nr8), (8, nr1), (4, nr11), (20, nr1), (8, nr8)]
private noncomputable def prRow_92 : List NestedPairRule := expandRle [(24, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_93 : List NestedPairRule := expandRle [(23, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_94 : List NestedPairRule := expandRle [(22, nr8), (4, nr1), (4, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_95 : List NestedPairRule := expandRle [(21, nr8), (12, nr1), (4, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_96 : List NestedPairRule := expandRle [(20, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_97 : List NestedPairRule := expandRle [(19, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_98 : List NestedPairRule := expandRle [(18, nr8), (4, nr1), (4, nr11), (24, nr1), (8, nr8)]
private noncomputable def prRow_99 : List NestedPairRule := expandRle [(17, nr8), (12, nr1), (4, nr11), (16, nr1), (8, nr8)]
private noncomputable def prRow_100 : List NestedPairRule := expandRle [(16, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_101 : List NestedPairRule := expandRle [(15, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_102 : List NestedPairRule := expandRle [(14, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_103 : List NestedPairRule := expandRle [(13, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_104 : List NestedPairRule := expandRle [(12, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_105 : List NestedPairRule := expandRle [(11, nr8), (16, nr1), (4, nr11), (12, nr1), (8, nr8)]
private noncomputable def prRow_106 : List NestedPairRule := expandRle [(10, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_107 : List NestedPairRule := expandRle [(9, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_108 : List NestedPairRule := expandRle [(8, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_109 : List NestedPairRule := expandRle [(7, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_110 : List NestedPairRule := expandRle [(6, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_111 : List NestedPairRule := expandRle [(5, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_112 : List NestedPairRule := expandRle [(4, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_113 : List NestedPairRule := expandRle [(3, nr8), (20, nr1), (4, nr11), (8, nr1), (8, nr8)]
private noncomputable def prRow_114 : List NestedPairRule := expandRle [(2, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_115 : List NestedPairRule := expandRle [(1, nr8), (32, nr1), (8, nr8)]
private noncomputable def prRow_116 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (28, nr1), (1, nr25), (7, nr1)]
private noncomputable def prRow_117 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (28, nr1), (1, nr25), (7, nr1)]
private noncomputable def prRow_118 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (28, nr1), (1, nr25), (7, nr1)]
private noncomputable def prRow_119 : List NestedPairRule := expandRle [(1, nr23), (28, nr1), (1, nr25), (7, nr1)]
private noncomputable def prRow_120 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (25, nr1), (1, nr25), (6, nr1)]
private noncomputable def prRow_121 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (25, nr1), (1, nr25), (6, nr1)]
private noncomputable def prRow_122 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (25, nr1), (1, nr25), (6, nr1)]
private noncomputable def prRow_123 : List NestedPairRule := expandRle [(1, nr23), (25, nr1), (1, nr25), (6, nr1)]
private noncomputable def prRow_124 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (22, nr1), (1, nr25), (5, nr1)]
private noncomputable def prRow_125 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (22, nr1), (1, nr25), (5, nr1)]
private noncomputable def prRow_126 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (22, nr1), (1, nr25), (5, nr1)]
private noncomputable def prRow_127 : List NestedPairRule := expandRle [(1, nr23), (22, nr1), (1, nr25), (5, nr1)]
private noncomputable def prRow_128 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (19, nr1), (1, nr25), (4, nr1)]
private noncomputable def prRow_129 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (19, nr1), (1, nr25), (4, nr1)]
private noncomputable def prRow_130 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (19, nr1), (1, nr25), (4, nr1)]
private noncomputable def prRow_131 : List NestedPairRule := expandRle [(1, nr23), (19, nr1), (1, nr25), (4, nr1)]
private noncomputable def prRow_132 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (16, nr1), (1, nr25), (3, nr1)]
private noncomputable def prRow_133 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (16, nr1), (1, nr25), (3, nr1)]
private noncomputable def prRow_134 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (16, nr1), (1, nr25), (3, nr1)]
private noncomputable def prRow_135 : List NestedPairRule := expandRle [(1, nr23), (16, nr1), (1, nr25), (3, nr1)]
private noncomputable def prRow_136 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (13, nr1), (1, nr25), (2, nr1)]
private noncomputable def prRow_137 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (13, nr1), (1, nr25), (2, nr1)]
private noncomputable def prRow_138 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (13, nr1), (1, nr25), (2, nr1)]
private noncomputable def prRow_139 : List NestedPairRule := expandRle [(1, nr23), (13, nr1), (1, nr25), (2, nr1)]
private noncomputable def prRow_140 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (10, nr1), (1, nr25), (1, nr1)]
private noncomputable def prRow_141 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (10, nr1), (1, nr25), (1, nr1)]
private noncomputable def prRow_142 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (10, nr1), (1, nr25), (1, nr1)]
private noncomputable def prRow_143 : List NestedPairRule := expandRle [(1, nr23), (10, nr1), (1, nr25), (1, nr1)]
private noncomputable def prRow_144 : List NestedPairRule := expandRle [(1, nr23), (3, nr24), (7, nr1), (1, nr25)]
private noncomputable def prRow_145 : List NestedPairRule := expandRle [(1, nr23), (2, nr24), (7, nr1), (1, nr25)]
private noncomputable def prRow_146 : List NestedPairRule := expandRle [(1, nr23), (1, nr24), (7, nr1), (1, nr25)]
private noncomputable def prRow_147 : List NestedPairRule := expandRle [(1, nr23), (7, nr1), (1, nr25)]
private noncomputable def prRow_148 : List NestedPairRule := expandRle [(8, nr8)]
private noncomputable def prRow_149 : List NestedPairRule := expandRle [(7, nr8)]
private noncomputable def prRow_150 : List NestedPairRule := expandRle [(6, nr8)]
private noncomputable def prRow_151 : List NestedPairRule := expandRle [(5, nr8)]
private noncomputable def prRow_152 : List NestedPairRule := expandRle [(4, nr8)]
private noncomputable def prRow_153 : List NestedPairRule := expandRle [(3, nr8)]
private noncomputable def prRow_154 : List NestedPairRule := expandRle [(2, nr8)]
private noncomputable def prRow_155 : List NestedPairRule := expandRle [(1, nr8)]
private noncomputable def pairRuleRows_c0 : List (List NestedPairRule) := [prRow_0, prRow_1, prRow_2, prRow_3, prRow_4, prRow_5, prRow_6, prRow_7, prRow_8, prRow_9, prRow_10, prRow_11, prRow_12, prRow_13, prRow_14, prRow_15, prRow_16, prRow_17, prRow_18, prRow_19, prRow_20, prRow_21, prRow_22, prRow_23, prRow_24, prRow_25, prRow_26, prRow_27, prRow_28, prRow_29, prRow_30, prRow_31, prRow_32, prRow_33, prRow_34, prRow_35, prRow_36, prRow_37, prRow_38, prRow_39, prRow_40, prRow_41, prRow_42, prRow_43, prRow_44, prRow_45, prRow_46, prRow_47, prRow_48, prRow_49, prRow_50, prRow_51, prRow_52, prRow_53, prRow_54, prRow_55, prRow_56, prRow_57, prRow_58, prRow_59, prRow_60, prRow_61, prRow_62, prRow_63]
private noncomputable def pairRuleRows_c1 : List (List NestedPairRule) := [prRow_64, prRow_65, prRow_66, prRow_67, prRow_68, prRow_69, prRow_70, prRow_71, prRow_72, prRow_73, prRow_74, prRow_75, prRow_76, prRow_77, prRow_78, prRow_79, prRow_80, prRow_81, prRow_82, prRow_83, prRow_84, prRow_85, prRow_86, prRow_87, prRow_88, prRow_89, prRow_90, prRow_91, prRow_92, prRow_93, prRow_94, prRow_95, prRow_96, prRow_97, prRow_98, prRow_99, prRow_100, prRow_101, prRow_102, prRow_103, prRow_104, prRow_105, prRow_106, prRow_107, prRow_108, prRow_109, prRow_110, prRow_111, prRow_112, prRow_113, prRow_114, prRow_115, prRow_116, prRow_117, prRow_118, prRow_119, prRow_120, prRow_121, prRow_122, prRow_123, prRow_124, prRow_125, prRow_126, prRow_127]
private noncomputable def pairRuleRows_c2 : List (List NestedPairRule) := [prRow_128, prRow_129, prRow_130, prRow_131, prRow_132, prRow_133, prRow_134, prRow_135, prRow_136, prRow_137, prRow_138, prRow_139, prRow_140, prRow_141, prRow_142, prRow_143, prRow_144, prRow_145, prRow_146, prRow_147, prRow_148, prRow_149, prRow_150, prRow_151, prRow_152, prRow_153, prRow_154, prRow_155]
private noncomputable def pairRuleRows : List (List NestedPairRule) := pairRuleRows_c0 ++ pairRuleRows_c1 ++ pairRuleRows_c2

private theorem tables_nested_checked : checkPrecompNestedTable summary nestedCfg tr0Val gLeadVal baseVal nestedAccsTable = true := by decide
private theorem tables_iv_checked : checkPrecompIntervalsDag summary ivDag ivDagEntriesTable ivGuidesTable ivTable = true := by decide
private theorem tables_piv_checked : checkPrecompParityIntervals summary baseVal ivDag ivDagEntriesTable pivGuidesTable pivTable = true := by decide
private theorem tables_pure_checked : checkPrecompPureAddrsDag summary pureDag addrPool dagGroupsTable pureRepsTable pureTable = true := by decide
private theorem tables_mod_checked : checkPrecompModAddrs summary addrPool modRepsTable modTable = true := by decide
private theorem tables_disj_checked : checkPrecompDisjMode addrPool disjModeTable = true := by decide
private theorem shared_rules_checked : summary.checkNestedPairRows nestedCfg nestedAccsTable ivTable pivTable addrPool pureTable modTable disjModeTable pairRuleRows = true := by decide

/-- Intra-CTA shared-memory Data-Race-Freedom proved directly via `SyncModel.Before`
(real 2-level nested synchronization happens-before from `cta_sync_deadlock_free`) and general disjointness. -/
theorem shared_drf :
    summary.TrackedSharedDRF (memSpec (𝕜 := ℝ)) params binding SafePosSeqlenQ :=
  summary.trackedSharedDRF_of_nestedRows cta_sync_deadlock_free outer_lead_valid inner_base_valid
    tables_nested_checked tables_iv_checked tables_piv_checked tables_pure_checked tables_mod_checked tables_disj_checked shared_rules_checked inner_guard_valid

private theorem global_writes_checked :
    DrfSummary.checkGlobalWritesUniformSpanBytes summary.structuralView = true := by decide

private theorem hbuf_poly {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] [Spec.Transcendental 𝕜] :
    ∀ sz layout, ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout →
      ∀ (k₁ k₂ : ℕ) (o₁ o₂ : Spec.TensorLayout _),
        layout.outputs[k₁]? = some o₁ → layout.outputs[k₂]? = some o₂ →
        ∀ (L : Launch 𝕜),
          (o₁.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = true → o₁.buffer = none) ∧
          (o₁.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = true →
           o₂.hasBuffer (memSpec (𝕜 := 𝕜)).binding (memSpec (𝕜 := 𝕜)).params L = true → k₁ = k₂) := by
  intro sz layout hlay k₁ k₂ o₁ o₂ ho₁ ho₂ L
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec] at sz hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq; dsimp only at ho₁ ho₂
  have hno_dk : ∀ {T : Type} (o : Spec.TensorLayout T), o.buffer = some "params.dk_ptr" →
      o.hasBuffer binding params L = false := fun o hb => by
    unfold Spec.TensorLayout.hasBuffer; rw [hb]; rfl
  have hno_dv : ∀ {T : Type} (o : Spec.TensorLayout T), o.buffer = some "params.dv_ptr" →
      o.hasBuffer binding params L = false := fun o hb => by
    unfold Spec.TensorLayout.hasBuffer; rw [hb]; rfl
  match k₁, ho₁ with
  | 0, ho₁ =>
    injection ho₁ with h1; subst h1
    refine ⟨fun _ => rfl, fun _ hb₂ => ?_⟩
    match k₂, ho₂ with
    | 0, _ => rfl
    | 1, ho₂ => injection ho₂ with h2; subst h2; exact absurd hb₂ (by rw [hno_dk _ rfl]; decide)
    | 2, ho₂ => injection ho₂ with h2; subst h2; exact absurd hb₂ (by rw [hno_dv _ rfl]; decide)
    | _ + 3, ho₂ => cases ho₂
  | 1, ho₁ =>
    injection ho₁ with h1; subst h1
    exact ⟨fun hb₁ => absurd hb₁ (by rw [hno_dk _ rfl]; decide), fun hb₁ _ => absurd hb₁ (by rw [hno_dk _ rfl]; decide)⟩
  | 2, ho₁ =>
    injection ho₁ with h1; subst h1
    exact ⟨fun hb₁ => absurd hb₁ (by rw [hno_dv _ rfl]; decide), fun hb₁ _ => absurd hb₁ (by rw [hno_dv _ rfl]; decide)⟩
  | _ + 3, ho₁ => cases ho₁

/-- Inter-CTA & intra-CTA global `OneWriter` freedom across all `summary.globalWrites`. -/
theorem global_one_writer :
    summary.GlobalOneWriterUnder (memSpec (𝕜 := ℝ)) SafePosSeqlenQ := by
  have hlayout : ∀ sz, ∃ layout, ((memSpec (𝕜 := ℝ)).spec sz).Layout = some layout := by
    intro sz
    dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec]
    exact ⟨_, rfl⟩
  exact summary.globalOneWriter_of_uniformSpanBytes_allocOnly hlayout (hbuf_poly (𝕜 := ℝ)) global_writes_checked

/-- Master kernel-instantiated Data-Race-Freedom (`TrackedDRF`) theorem. -/
theorem drf_holds_under_safe :
    summary.TrackedDRFUnder (memSpec (𝕜 := ℝ)) params binding SafePosSeqlenQ :=
  summary.trackedDRFUnder_of_parts cta_sync_deadlock_free shared_drf global_one_writer

/-! ### Counterexample Disproof Without `SafePosSeqlenQ` (`seqlen_q = 0`) -/

section ZeroSeqlenQCounterexample

private noncomputable def memOfList : List (Addr × Cell ℝ) → Mem ℝ
  | [] => Mem.empty
  | (a, c) :: rest => (memOfList rest).wr a (some c)

private theorem memOfList_rd (l : List (Addr × Cell ℝ)) (a : Addr) :
    (memOfList l).rd a = l.lookup a := by
  induction l with
  | nil => simp [memOfList, Mem.rd_empty, List.lookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    simp only [memOfList, List.lookup]
    by_cases h : a = k
    · subst h; simp [Mem.rd_wr_eq]
    · have hne : (a == k) = false := beq_eq_false_iff_ne.mpr h
      rw [Mem.rd_wr_ne _ _ (Ne.symm h), hne, ih]

private theorem load_of_rd {m : Mem ℝ} {a : Addr} {w : Width} {v : Val ℝ}
    (h : m.rd a = some ⟨w, v⟩) : MemRead.load m a w = some v := by
  have hc : MemRead.cellAt? m a w = some v := by simp [MemRead.cellAt?, h]
  simp [MemRead.load, hc]

private theorem intAt?_of_rd {m : Mem ℝ} {a : Addr} {w : Width} {z : ℤ}
    (h : m.rd a = some ⟨w, .int z⟩) : MemRead.intAt? m a w = some z := by
  simp [MemRead.intAt?, load_of_rd h]

private theorem memIntFits_of_noPair (m : Mem ℝ)
    (hm : ∀ a c, m.rd a = some c →
      (∀ z, c.v = .int z → 0 ≤ z ∧ z < 2 ^ c.w.bits) ∧ (∀ lo hi, c.v ≠ .pair lo hi)) :
    MemIntFits m := by
  have hpart_none : ∀ {d k : Nat} {v : Val ℝ}, 0 < d → (∀ lo hi, v ≠ .pair lo hi) → Val.partAt d k v = none := by
    intro d k v hd hnp
    cases d with
    | zero => omega
    | succ d' =>
      cases v with
      | int _ | num _ _ => rfl
      | pair lo hi => exact absurd rfl (hnp lo hi)
  have hloadParts_ne : ∀ (fuel : Nat) (a : Addr) (w : Width) (z : ℤ),
      MemRead.loadParts m fuel a w ≠ some (.int z) := by
    intro fuel a w z
    cases fuel with
    | zero => simp [MemRead.loadParts]
    | succ n =>
      unfold MemRead.loadParts
      cases hw : w.half? with
      | none => simp
      | some h =>
        intro hcontra
        change ((MemRead.cellAt? m a h <|> MemRead.loadParts m n a h).bind fun v1 =>
          (MemRead.cellAt? m (a + h.bytes) h <|> MemRead.loadParts m n (a + h.bytes) h).bind fun v2 =>
            some (Val.pair v1 v2)) = some (.int z) at hcontra
        cases h1 : (MemRead.cellAt? m a h <|> MemRead.loadParts m n a h) with
        | none => rw [h1] at hcontra; cases hcontra
        | some v1 =>
          rw [h1] at hcontra
          cases h2 : (MemRead.cellAt? m (a + h.bytes) h <|> MemRead.loadParts m n (a + h.bytes) h) with
          | none => rw [h2] at hcontra; cases hcontra
          | some v2 => rw [h2] at hcontra; cases hcontra
  have hwider_pos : ∀ (w : Width) (d : Nat) (c : Width), (d, c) ∈ w.wider → 0 < d := by
    intro w d c hp
    cases w <;> simp [Width.wider] at hp
    all_goals rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  intro a w z hz
  unfold MemRead.load at hz
  cases hc : MemRead.cellAt? m a w with
  | some v =>
    rw [hc] at hz; change some v = some (.int z) at hz
    injection hz with hv; subst hv
    unfold MemRead.cellAt? at hc
    cases hr : m.rd a with
    | none => simp [hr] at hc
    | some cell =>
      simp only [Mem.memRead_rd, hr] at hc
      split_ifs at hc with hweq
      injection hc with hv; subst hweq
      exact (hm a cell hr).1 z hv
  | none =>
    rw [hc] at hz
    change ((if MemRead.zeroAt m a w.bytes = true then some (Val.int 0) else none) <|> _) = some (.int z) at hz
    by_cases hza : MemRead.zeroAt m a w.bytes = true
    · simp only [hza, ↓reduceIte] at hz
      change some (Val.int 0) = some (Val.int z) at hz
      injection hz with hz0; injection hz0 with hz0'; subst hz0'
      exact ⟨le_refl 0, by cases w <;> decide⟩
    · simp only [hza, Bool.false_eq_true, ↓reduceIte] at hz
      change ((do let h ← w.half?; let lo ← MemRead.cellAt? m a h; let hi ← MemRead.cellAt? m (a + h.bytes) h; pure (Val.pair lo hi)) <|> _) = some (.int z) at hz
      have hhalf_ne : (do let h ← w.half?; let lo ← MemRead.cellAt? m a h; let hi ← MemRead.cellAt? m (a + h.bytes) h; pure (Val.pair lo hi)) ≠ some (.int z) := by
        intro hc'
        cases hw : w.half? with
        | none => simp [hw] at hc'
        | some h =>
          rw [hw] at hc'
          cases hlo : MemRead.cellAt? m a h with
          | none => simp [hlo] at hc'
          | some lo =>
            cases hhi : MemRead.cellAt? m (a + h.bytes) h with
            | none => simp [hlo, hhi] at hc'
            | some hi => simp [hlo, hhi] at hc'
      cases hh : (do let h ← w.half?; let lo ← MemRead.cellAt? m a h; let hi ← MemRead.cellAt? m (a + h.bytes) h; pure (Val.pair lo hi)) with
      | some v =>
        rw [hh] at hz; change some v = some (.int z) at hz
        exact absurd (hh.trans hz) hhalf_ne
      | none =>
        rw [hh] at hz
        cases hwider : (w.wider.findSome? fun (d, c) =>
            if a % c.bytes % w.bytes = 0 then
              (MemRead.cellAt? m (a - a % c.bytes) c).bind fun v =>
                Val.partAt d (a % c.bytes / w.bytes) v <|> Val.intSliceAt d c w (a % c.bytes / w.bytes) v
            else none) with
        | none =>
          rw [hwider] at hz
          change MemRead.loadParts m 4 a w = some (.int z) at hz
          exact absurd hz (hloadParts_ne 4 a w z)
        | some v =>
          rw [hwider] at hz
          change some v = some (.int z) at hz
          injection hz with hvz; subst hvz
          obtain ⟨_, ⟨d, c⟩, _, hw_eq, hfn, _⟩ := List.findSome?_eq_some_iff.mp hwider
          have hmem : (d, c) ∈ w.wider := by rw [hw_eq]; simp
          have hd_pos : 0 < d := hwider_pos w d c hmem
          dsimp only at hfn; split_ifs at hfn
          unfold MemRead.cellAt? at hfn
          cases hr : m.rd (a - a % c.bytes) with
          | none => simp [Mem.memRead_rd, hr] at hfn
          | some cell =>
            simp only [Mem.memRead_rd, hr] at hfn
            split_ifs at hfn
            · simp only [Option.bind_some, hpart_none hd_pos (hm _ _ hr).2, Option.orElse_eq_orElse, Option.orElse_eq_or, Option.none_or] at hfn
              cases d with
              | zero => omega
              | succ d' =>
                cases hv : cell.v with
                | int _v =>
                  simp only [hv, Val.intSliceAt] at hfn
                  split_ifs at hfn
                  simp only [Option.some.injEq, Val.int.injEq] at hfn; subst hfn
                  exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩
                | num _ _ => simp [hv, Val.intSliceAt] at hfn
                | pair lo hi => exact absurd hv ((hm _ _ hr).2 lo hi)
            · simp at hfn

private def paramIntEntries : List (Addr × Width × ℤ) := [
  (8, .w64, 4096), (16, .w64, 65536), (32, .w64, 128), (40, .w64, 128),
  (56, .w64, 128), (64, .w64, 128),
  (80, .w64, 128), (88, .w64, 128), (96, .w32, 1), (100, .w32, 1),
  (104, .w32, 1), (176, .w32, 1), (180, .w32, 0), (184, .w32, 64),
  (188, .w32, 0), (192, .w32, 128), (196, .w32, 0), (204, .w32, 128), (212, .w32, 0),
  (224, .w64, 0), (232, .w64, 0), (240, .w64, 0), (248, .w64, 0),
  (264, .w64, 0), (388, .w32, 4294967295), (392, .w32, 4294967295),
  (442, .w8, 1), (448, .w64, 0), (456, .w64, 0), (464, .w8, 0),
  (488, .w64, 12288), (496, .w64, 16384), (504, .w64, 20480),
  (560, .w64, 128), (568, .w64, 128), (632, .w8, 0)
]

private noncomputable def paramEntries : List (Addr × Cell ℝ) :=
  paramIntEntries.map (fun (a, w, z) => (a, ⟨w, .int z⟩)) ++ [
    (216, ⟨.w32, .num .fp32 ((1 / 2 : ℝ) : ExtReal ℝ)⟩),
    (220, ⟨.w32, .num .fp32 ((1 / 2 / Real.log 2 : ℝ) : ExtReal ℝ)⟩),
    (384, ⟨.w32, .num .fp32 ((1 / 2 : ℝ) : ExtReal ℝ)⟩),
    (396, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩),
    (416, ⟨.w32, .num .fp32 ((0 : ℝ) : ExtReal ℝ)⟩)
  ]

private noncomputable def paramZeroLq : Mem ℝ := memOfList paramEntries

private theorem list_lookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: tl, k, v, h => by
    simp only [List.lookup] at h
    cases hb : (k == a)
    · rw [hb] at h; exact List.mem_cons_of_mem _ (list_lookup_mem h)
    · rw [hb] at h; have hka : k = a := beq_iff_eq.mp hb; subst hka; injection h with hbv; subst hbv; exact List.mem_cons_self

private theorem paramZeroLq_intFits : MemIntFits paramZeroLq := by
  apply memIntFits_of_noPair
  intro a c hr
  rw [paramZeroLq, memOfList_rd] at hr
  have hmem := list_lookup_mem hr
  rw [paramEntries, List.mem_append] at hmem
  rcases hmem with h1 | h2
  · rw [List.mem_map] at h1
    rcases h1 with ⟨⟨k, w, z⟩, hk, hpair⟩
    injection hpair with _ hc; subst hc
    have hok : paramIntEntries.all (fun e => decide (0 ≤ e.2.2 ∧ e.2.2 < 2 ^ e.2.1.bits)) = true := by decide
    have hzk := of_decide_eq_true (List.all_eq_true.mp hok _ hk)
    exact ⟨fun z' hz => by injection hz with h; subst h; exact hzk, fun _ _ h => by cases h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h2
    rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    all_goals exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩

private noncomputable def LZeroLq : Launch ℝ :=
  { nctaid := ⟨1, 1, 1⟩, ntid := some ⟨256, 1, 1⟩, param := paramZeroLq }

private noncomputable def writeBf16Row (base : Nat) : Nat → Mem ℝ → Mem ℝ
  | 0, m => m
  | k + 1, m => (writeBf16Row base k m).wr (base + 2 * k) (some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩)

private theorem writeBf16Row_rd_in (base : Nat) : ∀ (n k : Nat) (m : Mem ℝ), k < n →
    (writeBf16Row base n m).rd (base + 2 * k) = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩
  | 0, _, _, hk => by omega
  | n + 1, k, m, hk => by
    unfold writeBf16Row
    by_cases h : k = n
    · subst h; exact Mem.rd_wr_eq _ _ _
    · have hne : base + 2 * n ≠ base + 2 * k := by omega
      rw [Mem.rd_wr_ne _ _ hne]; exact writeBf16Row_rd_in base n k m (by omega)

private theorem writeBf16Row_rd_out (base : Nat) : ∀ (n a : Nat) (m : Mem ℝ),
    (∀ k < n, a ≠ base + 2 * k) → (writeBf16Row base n m).rd a = m.rd a
  | 0, _, _, _ => rfl
  | n + 1, a, m, h => by
    unfold writeBf16Row
    rw [Mem.rd_wr_ne _ _ (Ne.symm (h n (by omega)))]
    exact writeBf16Row_rd_out base n a m (fun k hk => h k (by omega))

private theorem writeBf16Row_rd_cases (base : Nat) : ∀ (n a : Nat) (m : Mem ℝ),
    (writeBf16Row base n m).rd a = some ⟨.w16, .num .bf16 ((0 : ℝ) : ExtReal ℝ)⟩ ∨
    (writeBf16Row base n m).rd a = m.rd a
  | 0, _, _ => Or.inr rfl
  | n + 1, a, m => by
    unfold writeBf16Row
    by_cases h : base + 2 * n = a
    · subst h; exact Or.inl (Mem.rd_wr_eq _ _ _)
    · rw [Mem.rd_wr_ne _ _ h]; exact writeBf16Row_rd_cases base n a m

private noncomputable def MZeroLq : Mem ℝ :=
  writeBf16Row 65536 8192 (writeBf16Row 4096 8192 Mem.empty)

private theorem memZeroLq_intFits : MemIntFits MZeroLq := by
  apply memIntFits_of_noPair
  intro a c hr
  rcases writeBf16Row_rd_cases 65536 8192 a _ with h1 | h1
  · rw [MZeroLq, h1] at hr; injection hr with hc; subst hc
    exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  · rw [MZeroLq, h1] at hr
    rcases writeBf16Row_rd_cases 4096 8192 a Mem.empty with h2 | h2
    · rw [h2] at hr; injection hr with hc; subst hc
      exact ⟨(fun _ h => by cases h), (fun _ _ h => by cases h)⟩
    · rw [h2, Mem.rd_empty] at hr; cases hr

set_option linter.internalConstructors false in
private def szZeroLq : (memSpec (𝕜 := ℝ)).Sizes :=
  ⟨1, 1, 1, 128, 64, 1, fun _ => 0, fun _ => 64⟩

private def sZeroLq : (memSpec (𝕜 := ℝ)).State szZeroLq :=
  fun _ _ i => Fin.elim0 i

private noncomputable def inpZeroLq : (memSpec (𝕜 := ℝ)).In szZeroLq :=
  { q := fun _ i => Fin.elim0 i
    k := fun _ _ _ _ => 0
    v := fun _ _ _ _ => 0
    dout := fun _ i => Fin.elim0 i
    softmax_lse := fun _ _ i => Fin.elim0 i
    dsoftmax_sum := fun _ _ i => Fin.elim0 i
    scale_softmax := 1 / 2
    window_size_left := -1
    window_size_right := -1
    softcap := 0
    alibi_slopes := none
    keySplit := fun _ => ⟨0, by decide⟩ }

private theorem paramZeroLq_intAt?_of_lookup (a : Addr) (w : Width) (z : ℤ)
    (h : paramIntEntries.lookup a = some (w, z)) :
    MemRead.intAt? paramZeroLq a w = some z := by
  apply intAt?_of_rd
  rw [paramZeroLq, memOfList_rd]
  have hrec : ∀ (l : List (Addr × Width × ℤ)) (r : List (Addr × Cell ℝ)),
      l.lookup a = some (w, z) →
      (l.map (fun (x : Addr × Width × ℤ) => (x.1, Cell.mk x.2.1 (.int x.2.2))) ++ r).lookup a = some (Cell.mk w (.int z)) := by
    intro l r hl
    induction l with
    | nil => cases hl
    | cons hd tl ih =>
      rcases hd with ⟨k, wk, zk⟩
      simp only [List.lookup, List.map_cons, List.cons_append] at hl ⊢
      cases hb : (a == k)
      · rw [hb] at hl; exact ih hl
      · rw [hb] at hl; injection hl with hp; rcases hp with ⟨rfl, rfl⟩; rfl
  exact hrec paramIntEntries _ h

private theorem paramZeroLq_load_fp32 (a : Addr) (v : ExtReal ℝ)
    (h : paramEntries.lookup a = some (Cell.mk .w32 (.num .fp32 v))) :
    MemRead.load paramZeroLq a .w32 = some (.num .fp32 v) :=
  load_of_rd (by rw [paramZeroLq, memOfList_rd]; exact h)

private theorem srcValue_nat (n : ℕ) : (⌞n⌟ : Option (SrcValue ℝ)) = some (.int n) := by
  unfold Spec.Lowering.srcValue; dsimp only [HasSpecEntryType.specEntryType]; rw [dif_pos (show ℕ = SpecEntryType.type ℝ .natural from rfl)]; rfl
private theorem srcValue_int (z : ℤ) : (⌞z⌟ : Option (SrcValue ℝ)) = some (.int z) := by
  unfold Spec.Lowering.srcValue; dsimp only [HasSpecEntryType.specEntryType]; rw [dif_pos (show ℤ = SpecEntryType.type ℝ .integer from rfl)]; rfl
private theorem srcValue_bool (b : Bool) : (⌞b⌟ : Option (SrcValue ℝ)) = some (.int (bif b then 1 else 0)) := by
  unfold Spec.Lowering.srcValue; dsimp only [HasSpecEntryType.specEntryType]; rw [dif_pos (show Bool = SpecEntryType.type ℝ .boolean from rfl)]; rfl
private theorem srcValue_real (r : ℝ) : (⌞r⌟ : Option (SrcValue ℝ)) = some (.real r) := by
  unfold Spec.Lowering.srcValue; dsimp only [HasSpecEntryType.specEntryType]; rw [dif_pos (show ℝ = SpecEntryType.type ℝ .real from rfl)]; rfl
private theorem srcValue_fin {n : ℕ} (i : Fin n) : (⌞i⌟ : Option (SrcValue ℝ)) = some (.int i.val) := by
  unfold Spec.Lowering.srcValue; dsimp only [HasSpecEntryType.specEntryType]; rw [dif_pos (show Fin n = SpecEntryType.type ℝ (.index n) from rfl)]; rfl
private theorem srcValue_opt_none : (⌞(none : Option ℝ)⌟ : Option (SrcValue ℝ)) = none := by
  unfold Spec.Lowering.srcValue; dsimp only [HasSpecEntryType.specEntryType]; rw [dif_pos (show Option ℝ = SpecEntryType.type ℝ (.optional .real) from rfl)]; rfl

private theorem pre_zeroLq :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec szZeroLq) params binding LZeroLq).pre sZeroLq inpZeroLq MZeroLq := by
  dsimp only [MemSpec.of, memSpec, CUDA.flash_attention_2.src.csrc.flash_attn.src.flash_bwd_launch_template.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel_spec, LoweredSpec.of, Spec.Lowering.lower, szZeroLq, sZeroLq, inpZeroLq]
  have hp8 := paramZeroLq_intAt?_of_lookup 8 .w64 4096 (by decide)
  have hp16 := paramZeroLq_intAt?_of_lookup 16 .w64 65536 (by decide)
  have hp32 := paramZeroLq_intAt?_of_lookup 32 .w64 128 (by decide)
  have hp40 := paramZeroLq_intAt?_of_lookup 40 .w64 128 (by decide)
  have hp56 := paramZeroLq_intAt?_of_lookup 56 .w64 128 (by decide)
  have hp64 := paramZeroLq_intAt?_of_lookup 64 .w64 128 (by decide)
  have hp80 := paramZeroLq_intAt?_of_lookup 80 .w64 128 (by decide)
  have hp88 := paramZeroLq_intAt?_of_lookup 88 .w64 128 (by decide)
  have hp96 := paramZeroLq_intAt?_of_lookup 96 .w32 1 (by decide)
  have hp100 := paramZeroLq_intAt?_of_lookup 100 .w32 1 (by decide)
  have hp104 := paramZeroLq_intAt?_of_lookup 104 .w32 1 (by decide)
  have hp176 := paramZeroLq_intAt?_of_lookup 176 .w32 1 (by decide)
  have hp180 := paramZeroLq_intAt?_of_lookup 180 .w32 0 (by decide)
  have hp184 := paramZeroLq_intAt?_of_lookup 184 .w32 64 (by decide)
  have hp188 := paramZeroLq_intAt?_of_lookup 188 .w32 0 (by decide)
  have hp192 := paramZeroLq_intAt?_of_lookup 192 .w32 128 (by decide)
  have hp196 := paramZeroLq_intAt?_of_lookup 196 .w32 0 (by decide)
  have hp204 := paramZeroLq_intAt?_of_lookup 204 .w32 128 (by decide)
  have hp212 := paramZeroLq_intAt?_of_lookup 212 .w32 0 (by decide)
  have hp224 := paramZeroLq_intAt?_of_lookup 224 .w64 0 (by decide)
  have hp232 := paramZeroLq_intAt?_of_lookup 232 .w64 0 (by decide)
  have hp240 := paramZeroLq_intAt?_of_lookup 240 .w64 0 (by decide)
  have hp248 := paramZeroLq_intAt?_of_lookup 248 .w64 0 (by decide)
  have hp264 := paramZeroLq_intAt?_of_lookup 264 .w64 0 (by decide)
  have hp388 := paramZeroLq_intAt?_of_lookup 388 .w32 4294967295 (by decide)
  have hp392 := paramZeroLq_intAt?_of_lookup 392 .w32 4294967295 (by decide)
  have hp442 := paramZeroLq_intAt?_of_lookup 442 .w8 1 (by decide)
  have hp448 := paramZeroLq_intAt?_of_lookup 448 .w64 0 (by decide)
  have hp456 := paramZeroLq_intAt?_of_lookup 456 .w64 0 (by decide)
  have hp464 := paramZeroLq_intAt?_of_lookup 464 .w8 0 (by decide)
  have hp632 := paramZeroLq_intAt?_of_lookup 632 .w8 0 (by decide)
  have hf216 : MemRead.load paramZeroLq 216 .w32 = some (.num .fp32 ((1 / 2 : ℝ) : ExtReal ℝ)) :=
    paramZeroLq_load_fp32 216 _ (by simp [paramEntries, paramIntEntries, List.lookup])
  have hf220 : MemRead.load paramZeroLq 220 .w32 = some (.num .fp32 ((1 / 2 / Real.log 2 : ℝ) : ExtReal ℝ)) :=
    paramZeroLq_load_fp32 220 _ (by simp [paramEntries, paramIntEntries, List.lookup])
  have hf384 : MemRead.load paramZeroLq 384 .w32 = some (.num .fp32 ((1 / 2 : ℝ) : ExtReal ℝ)) :=
    paramZeroLq_load_fp32 384 _ (by simp [paramEntries, paramIntEntries, List.lookup])
  have hf396 : MemRead.load paramZeroLq 396 .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    paramZeroLq_load_fp32 396 _ (by simp [paramEntries, paramIntEntries, List.lookup])
  have hf416 : MemRead.load paramZeroLq 416 .w32 = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) :=
    paramZeroLq_load_fp32 416 _ (by simp [paramEntries, paramIntEntries, List.lookup])
  refine ⟨?_, ?_⟩
  · unfold Spec.Numerics.sigmaRange
    refine ⟨by norm_num, (fun _ i => Fin.elim0 i), (fun _ _ _ _ => by norm_num), (fun _ _ _ _ => by norm_num),
      ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, Or.inl rfl,
      (fun _ ha => nomatch ha), (fun _ i => Fin.elim0 i), (fun _ _ i => Fin.elim0 i),
      (fun _ _ i => Fin.elim0 i), (fun _ => ⟨by omega, by omega⟩), (fun _ => ⟨by omega, by omega⟩),
      (fun _ _ i => Fin.elim0 i)⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- q (`Fin 0`)
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]; rintro ⟨_, ⟨i, hi⟩, _⟩; exact absurd hi (Nat.not_lt_zero _)
    · -- k
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb⟩, ⟨j_v, hj⟩, ⟨g_v, hg⟩, ⟨d_v, hd⟩, ⟨⟩⟩
      change b_v < 1 at hb; change j_v < 64 at hj; change g_v < 1 at hg; change d_v < 128 at hd
      obtain rfl : b_v = 0 := by omega
      obtain rfl : g_v = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
        Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.HasSpecEntryType.specEntryType]
      simp only [SpecEntryType.type, SpecEntryType.lower, cast_eq, ↓reduceDIte, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LZeroLq,
        hp8, hp32, hp56, hp80, hp232]
      have haddr : 4096 + (0 * signedBits Width.w64 128 + (j_v : ℤ) * signedBits Width.w64 128 + 0 * signedBits Width.w64 128 + (d_v : ℤ)) * 2 = 4096 + 2 * ((j_v * 128 + d_v : ℕ) : ℤ) := by
        have h128 : signedBits Width.w64 128 = 128 := by decide
        rw [h128]; push_cast; ring
      rw [haddr]
      refine ⟨by omega, ?_⟩
      rw [show (4096 + 2 * ((j_v * 128 + d_v : ℕ) : ℤ)).toNat = 4096 + 2 * (j_v * 128 + d_v) by omega]
      exact load_of_rd (by unfold MZeroLq; rw [writeBf16Row_rd_out 65536 8192 (4096 + 2 * (j_v * 128 + d_v)) _ (fun j hj' => by omega)]; exact writeBf16Row_rd_in 4096 8192 (j_v * 128 + d_v) Mem.empty (by omega))
    · -- v
      dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, hb⟩, ⟨j_v, hj⟩, ⟨g_v, hg⟩, ⟨d_v, hd⟩, ⟨⟩⟩
      change b_v < 1 at hb; change j_v < 64 at hj; change g_v < 1 at hg; change d_v < 128 at hd
      obtain rfl : b_v = 0 := by omega
      obtain rfl : g_v = 0 := by omega
      dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, Spec.Lowering.tensor_nil,
        Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.HasSpecEntryType.specEntryType]
      simp only [SpecEntryType.type, SpecEntryType.lower, cast_eq, ↓reduceDIte, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LZeroLq,
        hp16, hp40, hp64, hp88, hp232]
      have haddr : 65536 + (0 * signedBits Width.w64 128 + (j_v : ℤ) * signedBits Width.w64 128 + 0 * signedBits Width.w64 128 + (d_v : ℤ)) * 2 = 65536 + 2 * ((j_v * 128 + d_v : ℕ) : ℤ) := by
        have h128 : signedBits Width.w64 128 = 128 := by decide
        rw [h128]; push_cast; ring
      rw [haddr]
      refine ⟨by omega, ?_⟩
      rw [show (65536 + 2 * ((j_v * 128 + d_v : ℕ) : ℤ)).toNat = 65536 + 2 * (j_v * 128 + d_v) by omega]
      exact load_of_rd (writeBf16Row_rd_in 65536 8192 (j_v * 128 + d_v) _ (by omega))
    all_goals
      try (
        dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withAllocation,
          Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
        rw [Spec.Lowering.Tolerance.holds_none]
        first
        | (rintro ⟨_, ⟨i, hi⟩, _⟩; exact absurd hi (Nat.not_lt_zero _))
        | (rintro ⟨_, _, ⟨i, hi⟩, _⟩; exact absurd hi (Nat.not_lt_zero _))
        | (rintro ⟨_, _, _, ⟨i, hi⟩, _⟩; exact absurd hi (Nat.not_lt_zero _))
        | (rintro ⟨⟨b_v, hb⟩, ⟨h_v, hh⟩, ⟨⟩⟩;
           dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
             Spec.Lowering.tensor_nil, Spec.Lowering.absent, Spec.Lowering.srcValue, Spec.HasSpecEntryType.specEntryType];
           simp only [SpecEntryType.type, SpecEntryType.lower, cast_eq, ↓reduceDIte, Bool.false_and,
             Bool.false_eq_true, ↓reduceIte, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same];
           rfl))
      try (
        dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withAllocation,
          Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
        rw [Spec.Lowering.Tolerance.holds_none]
        first
        | (rintro ⟨⟨b_v, hb⟩, ⟨⟩⟩;
           try (change b_v < 3 at hb; interval_cases b_v)
           all_goals
            (dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
              Spec.Lowering.tensor_nil, Spec.Lowering.absent];
             simp only [srcValue_nat, srcValue_int, srcValue_bool, srcValue_real, srcValue_fin, srcValue_opt_none,
               Bool.false_and, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same];
             lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LZeroLq,
               hp8, hp16, hp32, hp40, hp56, hp64, hp80, hp88, hp96, hp100, hp104, hp176, hp180, hp184, hp188, hp192,
               hp196, hp204, hp212, hp224, hp232, hp240, hp248, hp264, hp388, hp392, hp442, hp448, hp456, hp464, hp632,
               hf216, hf220, hf384, hf396, hf416, SrcValue.Same, SrcType.decode, signedBits];
             try simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true, true_and, and_true]; try rfl; try decide))
        | (rintro ⟨⟩;
           dsimp (config := { instances := true }) only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
             Spec.Lowering.tensor_nil, Spec.Lowering.absent];
           simp only [srcValue_nat, srcValue_int, srcValue_bool, srcValue_real, srcValue_fin, srcValue_opt_none,
             Bool.false_and, Bool.false_eq_true, ↓reduceIte, Spec.Lowering.Tolerance.elemHolds_none, SrcValue.Same];
           lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, LZeroLq,
             hp8, hp16, hp32, hp40, hp56, hp64, hp80, hp88, hp96, hp100, hp104, hp176, hp180, hp184, hp188, hp192,
             hp196, hp204, hp212, hp224, hp232, hp240, hp248, hp264, hp388, hp392, hp442, hp448, hp456, hp464, hp632,
             hf216, hf220, hf384, hf396, hf416, SrcValue.Same, SrcType.decode, signedBits, Spec.Transcendental.log];
           try simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true, true_and, and_true, div_div]; try rfl; try (right; exact ⟨by norm_num, rfl⟩); try norm_num; try omega; try decide))
    all_goals exact Or.inr ⟨by norm_num, by simp⟩

private def evalPure : (Var → Option ℤ) → SymTerm → Option ℤ
  | _, .const c => some c
  | env, .var v => env v
  | _, .unknown => none
  | env, .app1 f a => if f.isData then none else (evalPure env a).bind f.eval
  | env, .app2 f a b =>
    match f with
    | .cutValue _ _ => none
    | _ => if f.isData then none else (evalPure env a).bind fun za => (evalPure env b).bind fun zb => f.eval za zb
  | env, .app3 .selp c a b =>
    (evalPure env c).bind fun zc => if zc = 1 then evalPure env a else evalPure env b
  | _, .app3 _ _ _ _ => none

private theorem evalVal_of_evalPure {env : Var → Option (Val ℝ)} {ienv : Var → Option ℤ} (M₀ : Mem ℝ)
    (hagree : ∀ v z, ienv v = some z → env v = some (.int z)) :
    ∀ {x : SymTerm} {z : ℤ}, evalPure ienv x = some z → x.evalVal env M₀ = some (.int z)
  | .const c, _, h => by simp [evalPure] at h; subst h; rfl
  | .var v, _, h => hagree v _ h
  | .unknown, _, h => by cases h
  | .app1 f a, z, h => by
    unfold evalPure at h
    cases hd : f.isData
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨za, ha, hf⟩ := h
      rw [SymTerm.evalVal, evalVal_of_evalPure M₀ hagree ha]
      simp only [Option.bind_eq_bind, Option.bind_some, Fn1.evalVal_int hd M₀ za, hf]; rfl
    · simp [hd] at h
  | .app2 f a b, z, h => by
    unfold evalPure at h
    have hnc : ∀ s w, f ≠ .cutValue s w := by intro s w rfl; cases h
    have hd : f.isData = false := by
      cases f <;> simp at h ⊢
      all_goals try (by_contra h1; simp [h1] at h)
    have h' : (evalPure ienv a).bind (fun za => (evalPure ienv b).bind fun zb => f.eval za zb) = some z := by
      cases f <;> simp [hd] at h ⊢ <;> exact h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h'
    obtain ⟨za, ha, zb, hb, hf⟩ := h'
    rw [SymTerm.evalVal, evalVal_of_evalPure M₀ hagree ha, evalVal_of_evalPure M₀ hagree hb]
    simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal_int hd hnc env M₀ za zb, hf]; rfl
  | .app3 f c a b, z, h => by
    cases f with
    | selp =>
      unfold evalPure at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨zc, hc, hbr⟩ := h
      rw [SymTerm.evalVal, evalVal_of_evalPure M₀ hagree hc]
      simp only [Option.bind_eq_bind, Option.bind_some, Val.int.injEq]
      by_cases h1 : zc = 1
      · simp only [h1, ↓reduceIte] at hbr ⊢; exact evalVal_of_evalPure M₀ hagree hbr
      · simp only [h1, ↓reduceIte] at hbr ⊢; exact evalVal_of_evalPure M₀ hagree hbr
    | _ => cases h

private def zeroLqIntEnv (t : Nat) (p? : Option Nat) (iters : List (Nat × Nat)) : Var → Option ℤ
  | .tid => some (t : ℤ)
  | .accessPart => p?.map (fun p => (p : ℤ))
  | .iter d => (iters.lookup d).map (fun k => (k : ℤ))
  | .sreg .ctaidX | .sreg .ctaidY | .sreg .ctaidZ => some 0
  | .sreg .nctaidX | .sreg .nctaidY | .sreg .nctaidZ => some 1
  | .sreg .ntidX => some 256
  | .sreg .ntidY | .sreg .ntidZ => some 1
  | .sreg .tidX => some (t : ℤ)
  | .sreg .tidY | .sreg .tidZ => some 0
  | .sreg .laneid => some ((t % 32 : Nat) : ℤ)
  | .param off w =>
    match paramIntEntries.lookup off with
    | some (w', z) => if w' == w then some z else none
    | none => none
  | _ => none

private theorem zeroLqIntEnv_agree_access (t p : Nat) (ht : t < 256) (iters : List (Nat × Nat)) :
    ∀ v z, zeroLqIntEnv t (some p) iters v = some z →
      accessValEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ t p iters v = some (.int z) := by
  intro v z hv
  cases v with
  | tid => simp [zeroLqIntEnv] at hv; subst hv; rfl
  | accessPart => simp [zeroLqIntEnv] at hv; subst hv; rfl
  | iter d =>
    cases hlk : iters.lookup d with
    | none => simp [zeroLqIntEnv, hlk] at hv
    | some k => simp [zeroLqIntEnv, hlk] at hv; subst hv; simp [accessValEnv, hlk]
  | sreg r =>
    cases r <;> simp [zeroLqIntEnv] at hv <;> subst hv
    all_goals
      simp [accessValEnv, cutThreadEnv, withCutVal, threadEnv, LZeroLq, Launch.sreg, Launch.localTid,
        Launch.clustered, Dim3.size, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht]
  | param off w =>
    simp only [zeroLqIntEnv] at hv
    cases hlk : paramIntEntries.lookup off with
    | none => rw [hlk] at hv; cases hv
    | some p' =>
      rcases p' with ⟨w', z'⟩
      rw [hlk] at hv; dsimp only at hv
      split_ifs at hv with hweq
      have hweq' : w' = w := beq_iff_eq.mp hweq; subst hweq'
      injection hv with hz; subst hz
      exact load_of_intAt? (paramZeroLq_intAt?_of_lookup off w' z' hlk)
  | _ => simp [zeroLqIntEnv] at hv

private theorem zeroLqIntEnv_agree_iter (t : Nat) (ht : t < 256) (iters : List (Nat × Nat)) :
    ∀ v z, zeroLqIntEnv t none iters v = some z →
      iterListEnv (cutThreadEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ t) iters v = some (.int z) := by
  intro v z hv
  cases v with
  | tid => simp [zeroLqIntEnv] at hv; subst hv; rfl
  | accessPart => simp [zeroLqIntEnv] at hv
  | iter d =>
    cases hlk : iters.lookup d with
    | none => simp [zeroLqIntEnv, hlk] at hv
    | some k => simp [zeroLqIntEnv, hlk] at hv; subst hv; simp [iterListEnv, hlk]
  | sreg r =>
    cases r <;> simp [zeroLqIntEnv] at hv <;> subst hv
    all_goals
      simp [iterListEnv, cutThreadEnv, withCutVal, threadEnv, LZeroLq, Launch.sreg, Launch.localTid,
        Launch.clustered, Dim3.size, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht]
  | param off w =>
    simp only [zeroLqIntEnv] at hv
    cases hlk : paramIntEntries.lookup off with
    | none => rw [hlk] at hv; cases hv
    | some p' =>
      rcases p' with ⟨w', z'⟩
      rw [hlk] at hv; dsimp only at hv
      split_ifs at hv with hweq
      have hweq' : w' = w := beq_iff_eq.mp hweq; subst hweq'
      injection hv with hz; subst hz
      exact load_of_intAt? (paramZeroLq_intAt?_of_lookup off w' z' hlk)
  | _ => simp [zeroLqIntEnv] at hv

private theorem zeroLq_evalVal {t p : Nat} (ht : t < 256) {iters : List (Nat × Nat)} {x : SymTerm} {z : ℤ}
    (hev : evalPure (zeroLqIntEnv t (some p) iters) x = some z) :
    x.evalVal (accessValEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ t p iters) MZeroLq = some (.int z) :=
  evalVal_of_evalPure MZeroLq (zeroLqIntEnv_agree_access t p ht iters) hev

private theorem zeroLq_evalVal_iter {t : Nat} (ht : t < 256) {iters : List (Nat × Nat)} {x : SymTerm} {z : ℤ}
    (hev : evalPure (zeroLqIntEnv t none iters) x = some z) :
    x.evalVal (iterListEnv (cutThreadEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ t) iters) MZeroLq = some (.int z) :=
  evalVal_of_evalPure MZeroLq (zeroLqIntEnv_agree_iter t ht iters) hev

private def zlqG0 : SyncGroupSummary := summary.sync.groups[0]!
private def zlqLoop0 : SyncItemSummary := zlqG0.items[0]!
private def zlqLsite : Nat := match zlqLoop0 with | .loop _ s _ _ _ _ _ => s | _ => 0
private def zlqLg0 : SymTerm := match zlqLoop0 with | .loop _ _ _ lg _ _ _ => lg | _ => .const 0
private def zlqTr0 : SymTerm := match zlqLoop0 with | .loop _ _ _ _ tr _ _ => tr | _ => .const 0
private def zlqTh : SymTerm := match zlqLoop0 with | .loop _ _ _ _ _ th _ => th | _ => .const 0
private def zlqBody0 : List SyncItemSummary := match zlqLoop0 with | .loop _ _ _ _ _ _ b => b | _ => []

/-- Concrete Lean-checked counterexample disproof of unconditional `TrackedSharedDRF`:
at `seqlen_q = 0, seqlen_k = 1`, prologue `cp.async` (`id = 1`) writes shared address `49152`,
skips the inner `m_block` loop (and its only `cp.async.wait_all`), and races with epilogue shared access
(`id = 116`) at shared address `49152` with no `SyncModel.Before` path in either direction! -/
theorem not_tracked_shared_drf_zero_seqlen_q :
    ¬ summary.TrackedSharedDRF (memSpec (𝕜 := ℝ)) params binding := by
  intro hDrf
  have hpair := hDrf 1 (by decide) 116 (by decide)
  unfold DrfSummary.TrackedPairSafe at hpair
  have ha1 : summary.sharedAccesses[1]? = some summary.sharedAccesses[1] := List.getElem?_eq_getElem (by decide)
  have ha2 : summary.sharedAccesses[116]? = some summary.sharedAccesses[116] := List.getElem?_eq_getElem (by decide)
  rw [ha1, ha2] at hpair
  have hL : summary.sync.LaunchFits (memSpec (𝕜 := ℝ)).block LZeroLq :=
    ⟨rfl, by decide, by decide, by decide, by decide, paramZeroLq_intFits⟩
  have hS : (memSpec (𝕜 := ℝ)).Specialized LZeroLq := fun _ hd => nomatch hd
  have hcf : summary.sync.cutFacts = [] := by decide
  have hcuts : summary.sync.CutValSatisfies LZeroLq MZeroLq zeroCutVal := by
    intro f hf; rw [hcf] at hf; cases hf
  have hocc1 : summary.ActiveSharedOcc LZeroLq ⟨0, 0, 0⟩ MZeroLq zeroCutVal summary.sharedAccesses[1] 0 8 [(0, 0)] := by
    refine ⟨by decide, by decide, ⟨by decide, ?_⟩, ?_⟩
    · intro d trips k hm hk
      change (d, trips) ∈ [(0, summary.sharedAccesses[1].iters[0]!.2)] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      refine ⟨1, ?_, by decide⟩
      unfold evalInt
      rw [zeroLq_evalVal_iter (t := 0) (by decide) (iters := [(0, 0)]) (x := summary.sharedAccesses[1].iters[0]!.2) (z := 1) (by decide)]
    · exact zeroLq_evalVal (t := 0) (p := 8) (by decide) (iters := [(0, 0)]) (z := 1) (by decide)
  have hocc2 : summary.ActiveSharedOcc LZeroLq ⟨0, 0, 0⟩ MZeroLq zeroCutVal summary.sharedAccesses[116] 0 0 [(0, 0)] := by
    refine ⟨by decide, by decide, ⟨by decide, ?_⟩, ?_⟩
    · intro d trips k hm hk
      change (d, trips) ∈ [(0, summary.sharedAccesses[116].iters[0]!.2)] at hm
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      refine ⟨1, ?_, by decide⟩
      unfold evalInt
      rw [zeroLq_evalVal_iter (t := 0) (by decide) (iters := [(0, 0)]) (x := summary.sharedAccesses[116].iters[0]!.2) (z := 1) (by decide)]
    · exact zeroLq_evalVal (t := 0) (p := 0) (by decide) (iters := [(0, 0)]) (z := 1) (by decide)
  rcases hpair (Or.inl (by decide)) LZeroLq MZeroLq szZeroLq sZeroLq inpZeroLq zeroCutVal ⟨0, 0, 0⟩
      trivial hL memZeroLq_intFits hS pre_zeroLq hcuts ⟨by decide, by decide, by decide⟩
      0 8 [(0, 0)] 0 0 [(0, 0)] hocc1 hocc2 (by decide) with hord | hdisj
  · have hncw := (cta_sync_deadlock_free_uncond LZeroLq MZeroLq szZeroLq sZeroLq inpZeroLq zeroCutVal ⟨0, 0, 0⟩
      trivial hL memZeroLq_intFits hS pre_zeroLq hcuts ⟨by decide, by decide, by decide⟩).2.2.2.2.1
    have hEnv0 : cutThreadEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ 0 =
        iterListEnv (cutThreadEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ 0) [] := by
      funext v; cases v <;> rfl
    have htr0 : evalInt (cutThreadEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ 0) MZeroLq zlqTr0 = some 1 := by
      unfold evalInt
      rw [hEnv0, zeroLq_evalVal_iter (t := 0) (by decide) (iters := []) (x := zlqTr0) (z := 1) (by decide)]
    have hloops_all : zlqBody0.all (fun it => match it with | .loop _ _ _ lg _ _ _ => evalPure (zeroLqIntEnv 0 none [(0, 0)]) lg == some 0 | _ => true) = true := by decide
    have hloops : ∀ d s p lg tr th' b, SyncItemSummary.loop d s p lg tr th' b ∈ zlqBody0 →
        evalInt (iterListEnv (cutThreadEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ 0) [(0, 0)]) MZeroLq lg = some 0 := by
      intro d s p lg tr th' b hmem
      have h1 := List.all_eq_true.mp hloops_all _ hmem
      simp only [beq_iff_eq] at h1
      unfold evalInt
      rw [zeroLq_evalVal_iter (t := 0) (by decide) h1]
    have hbars_all : zlqBody0.all (fun it => match it with | .op _ bp gb (.barSync 0 _) _ => !(bp < 10322) || (evalPure (zeroLqIntEnv 0 none [(0, 0)]) gb == some 0) | _ => true) = true := by decide
    have hbars : ∀ s bp gb cnt? num, SyncItemSummary.op s bp gb (.barSync 0 cnt?) num ∈ zlqBody0 →
        bp < 10322 → evalInt (iterListEnv (cutThreadEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ 0) [(0, 0)]) MZeroLq gb = some 0 := by
      intro s bp gb cnt? num hmem hlt
      have h1 := List.all_eq_true.mp hbars_all _ hmem
      simp only [hlt, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
      unfold evalInt
      rw [zeroLq_evalVal_iter (t := 0) (by decide) h1]
    have he1 : summary.sharedAccesses[1].engine = true := by decide
    have he2 : summary.sharedAccesses[116].engine = false := by decide
    have hsp1 : summary.sharedAccesses[1].syncPath = [10000, 10322] := by decide
    have hsp2 : summary.sharedAccesses[116].syncPath = [10000, 41118] := by decide
    have hlt12 : 10322 < 41118 := by decide
    exact not_syncHbOrdered_of_unwaited_outer_copy hncw (rfl : LZeroLq.ntid = some ⟨256, 1, 1⟩) (by decide)
      (by decide) (rfl : summary.sync.groups = [zlqG0]) (by decide)
      (rfl : zlqG0.items = [.loop 0 zlqLsite 10000 zlqLg0 zlqTr0 zlqTh zlqBody0]) (by decide) htr0
      (by decide : checkBodyUnwaitedCopy summary.sync.ntid 10322 4 zlqBody0 = true) hloops hbars
      he1 he2 hsp1 hsp2 rfl hlt12 hord
  · have ha1_ev : evalInt (accessValEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ 0 8 [(0, 0)]) MZeroLq summary.sharedAccesses[1].addr = some 49152 := by
      unfold evalInt; rw [zeroLq_evalVal (t := 0) (p := 8) (by decide) (iters := [(0, 0)]) (z := 49152) (by decide)]
    have ha2_ev : evalInt (accessValEnv zeroCutVal LZeroLq ⟨0, 0, 0⟩ 0 0 [(0, 0)]) MZeroLq summary.sharedAccesses[116].addr = some 49152 := by
      unfold evalInt; rw [zeroLq_evalVal (t := 0) (p := 0) (by decide) (iters := [(0, 0)]) (z := 49152) (by decide)]
    rcases hdisj 49152 49152 ha1_ev ha2_ev with hd | hb
    · have h1 := hd.1
      change ((summary.sharedAccesses[1].bytes : ℤ) ≤ (49152 - 49152) % 4294967296) at h1
      have hpos : 1 ≤ (summary.sharedAccesses[1].bytes : ℤ) := by decide
      omega
    · obtain ⟨_, _, hcases⟩ := hb
      rcases hcases with ⟨ha, _⟩ | ⟨hm, _⟩ | ⟨_, _, hl, _⟩
      · exact absurd ha (by decide)
      · exact absurd hm (by decide)
      · exact absurd hl (by decide)

end ZeroSeqlenQCounterexample

#print axioms not_tracked_shared_drf_zero_seqlen_q

#print axioms cta_sync_deadlock_free
#print axioms shared_drf
#print axioms global_one_writer
#print axioms drf_holds_under_safe

end FA_2.flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel.sm100_f1c1de48c8.DRF
