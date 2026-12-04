import FA3.prepare_varlen_num_blocks_kernel.sm90_0ff0e8b95b.Internal.Functional.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`FA3/#3184`: `prepare_varlen_num_blocks_kernel` Division by Zero)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproof of unconditional DAG cut well-definedness (`CutLineHoldsAtRV`) on the **unmodified**
`prepare_varlen_num_blocks_kernel_spec` (`0ff0e8b95b`, `NumWarps = 1`, `Sort = false`).

When `B = 1`, `seqlen_q = [1]`, `seqlen_k = [0]`, `kBlockM = 64`, `kBlockN = 64`,
`num_head = 1`, `qhead_per_khead = 1`, `num_sm = 1`, and `num_splits_static = 2`:
- Every precondition (`LaunchFits`, `MemIntFits`, `Specialized`, `LoweredSpec.pre`) holds;
- Every strictly earlier cut line (`site ∈ {71, 85, 140, 170}`) holds and produces
  `total_blocks = 0` (`cuts 170 0 0 = 0`);
- At cut line `site = 183` (`flash_prepare_scheduler.cu:158`, `num_splits_dynamic`),
  `blocks_per_sm = static_cast<int>(ceilf(0.0f * 1.1f * 1.0f / 1.0f)) = 0`, so PTX `div.s32`
  divides by zero and evaluates to `none` (unspecified PTX behavior / C++ UB).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN5flash32prepare_varlen_num_blocks_kernelILi1ELb0EEEviiiPKiS2_S2_S2_S2_S2_iiiiiN7cutlass10FastDivmodES4_PiS5_S5_S5_S5_bbbi
open CUDA.flash_attention_3.src.hopper.flash_prepare_scheduler
open FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional (summary)

namespace FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Disproof

/-- Structural projection of the emitted `Functional/Summary.lean` carrying the exact `ntid`,
`params`, `cutLines`, and `cutFacts` of `prepare_varlen_num_blocks_kernel` (`0ff0e8b95b`). -/
def structSummary : StructuralSummary :=
  { ntid := summary.ntid
    params := summary.params
    writes := []
    reads := []
    cutLines := summary.cutLines
    cutFacts := summary.cutFacts }

/-! ## 1. Concrete Counterexample Launch (`B = 1, seqlen_q = [1], seqlen_k = [0], num_splits_static = 2`) -/

private noncomputable def paramList3184 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w32, .int 1⟩),
  (4,   ⟨.w32, .int 0⟩),
  (8,   ⟨.w32, .int 0⟩),
  (16,  ⟨.w64, .int 0⟩),
  (24,  ⟨.w64, .int 0⟩),
  (32,  ⟨.w64, .int 0⟩),
  (40,  ⟨.w64, .int 0⟩),
  (48,  ⟨.w64, .int 0⟩),
  (56,  ⟨.w64, .int 0⟩),
  (64,  ⟨.w32, .int 1⟩),
  (68,  ⟨.w32, .int 1⟩),
  (72,  ⟨.w32, .int 1⟩),
  (76,  ⟨.w32, .int 1⟩),
  (80,  ⟨.w32, .int 2⟩),
  (84,  ⟨.w32, .int 64⟩),
  (88,  ⟨.w32, .int 2147483648⟩),
  (92,  ⟨.w32, .int 5⟩),
  (96,  ⟨.w32, .int 64⟩),
  (100, ⟨.w32, .int 2147483648⟩),
  (104, ⟨.w32, .int 5⟩),
  (112, ⟨.w64, .int 0⟩),
  (120, ⟨.w64, .int 4096⟩),
  (128, ⟨.w64, .int 8192⟩),
  (136, ⟨.w64, .int 0⟩),
  (144, ⟨.w64, .int 0⟩),
  (152, ⟨.w8,  .int 0⟩),
  (153, ⟨.w8,  .int 0⟩),
  (154, ⟨.w8,  .int 0⟩),
  (156, ⟨.w32, .int 16⟩)
]

private noncomputable def paramMem3184 : Mem ℝ := writeParams paramList3184

private theorem rd_paramMem3184 (a : Addr) : paramMem3184.rd a = paramList3184.lookup a :=
  rd_writeParams_lookup paramList3184 a

private noncomputable def L3184 : Launch ℝ := {
  param := paramMem3184
  nctaid := ⟨1, 1, 1⟩
  ntid := some ⟨32, 1, 1⟩
}

private def sz3184 : Sizes := { B := 1 }

private def s3184 : (memSpec (𝕜 := ℝ)).State sz3184 := {
  num_splits_dynamic := fun _ => 0
  num_m_blocks := fun _ => 0
  varlen_batch_idx := none
  num_nheads_in_l2 := none
  tile_count_semaphore := none
}

private def i3184 : (memSpec (𝕜 := ℝ)).In sz3184 := {
  seqlen_q := fun _ => 1
  seqlen_k := fun _ => 0
  kBlockM := 64
  kBlockN := 64
  qhead_per_khead := 1
  num_head := 1
  num_sm := 1
  num_splits_static := 2
  max_kvblocks_in_l2 := 16
  is_causal := false
  packgqa := false
  «Sort» := false
  enable_pdl := false
}

private theorem memIntFits_empty : MemIntFits (Mem.empty (𝕜 := ℝ)) :=
  memIntFits_of_rd_num Mem.empty fun _ _ h => by simp [Mem.rd_empty] at h

private theorem launchFits_L3184 : structSummary.LaunchFits (memSpec (𝕜 := ℝ)).block L3184 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  have hparams : structSummary.params = [(40, Width.w64), (16, Width.w64), (64, Width.w32), (56, Width.w64),
    (48, Width.w64), (24, Width.w64), (32, Width.w64), (112, Width.w64), (144, Width.w64),
    (80, Width.w32), (156, Width.w32), (154, Width.w8), (72, Width.w32), (68, Width.w32),
    (128, Width.w64), (120, Width.w64), (136, Width.w64), (84, Width.w32), (0, Width.w32),
    (88, Width.w32), (92, Width.w32), (96, Width.w32), (4, Width.w32), (8, Width.w32),
    (100, Width.w32), (104, Width.w32), (76, Width.w32)] := rfl
  rw [hparams] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact Or.inl (paramFits_of_rd_int ((rd_paramMem3184 _).trans rfl) (by decide) (by decide))

set_option maxHeartbeats 8000000 in
private theorem pre_3184 :
    (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz3184) params binding L3184).pre s3184 i3184 Mem.empty := by
  have i0   := (intAt?_of_rd_int ((rd_paramMem3184 0).trans rfl)).2
  have i4   := (intAt?_of_rd_int ((rd_paramMem3184 4).trans rfl)).2
  have i8   := (intAt?_of_rd_int ((rd_paramMem3184 8).trans rfl)).2
  have i16  := (intAt?_of_rd_int ((rd_paramMem3184 16).trans rfl)).2
  have i24  := (intAt?_of_rd_int ((rd_paramMem3184 24).trans rfl)).2
  have i32  := (intAt?_of_rd_int ((rd_paramMem3184 32).trans rfl)).2
  have i40  := (intAt?_of_rd_int ((rd_paramMem3184 40).trans rfl)).2
  have i48  := (intAt?_of_rd_int ((rd_paramMem3184 48).trans rfl)).2
  have i56  := (intAt?_of_rd_int ((rd_paramMem3184 56).trans rfl)).2
  have i64  := (intAt?_of_rd_int ((rd_paramMem3184 64).trans rfl)).2
  have i68  := (intAt?_of_rd_int ((rd_paramMem3184 68).trans rfl)).2
  have i72  := (intAt?_of_rd_int ((rd_paramMem3184 72).trans rfl)).2
  have i76  := (intAt?_of_rd_int ((rd_paramMem3184 76).trans rfl)).2
  have i80  := (intAt?_of_rd_int ((rd_paramMem3184 80).trans rfl)).2
  have i84  := (intAt?_of_rd_int ((rd_paramMem3184 84).trans rfl)).2
  have i88  := (intAt?_of_rd_int ((rd_paramMem3184 88).trans rfl)).2
  have i92  := (intAt?_of_rd_int ((rd_paramMem3184 92).trans rfl)).2
  have i96  := (intAt?_of_rd_int ((rd_paramMem3184 96).trans rfl)).2
  have i100 := (intAt?_of_rd_int ((rd_paramMem3184 100).trans rfl)).2
  have i104 := (intAt?_of_rd_int ((rd_paramMem3184 104).trans rfl)).2
  have i112 := (intAt?_of_rd_int ((rd_paramMem3184 112).trans rfl)).2
  have i120 := (intAt?_of_rd_int ((rd_paramMem3184 120).trans rfl)).2
  have i128 := (intAt?_of_rd_int ((rd_paramMem3184 128).trans rfl)).2
  have i136 := (intAt?_of_rd_int ((rd_paramMem3184 136).trans rfl)).2
  have i144 := (intAt?_of_rd_int ((rd_paramMem3184 144).trans rfl)).2
  have i152 := (intAt?_of_rd_int ((rd_paramMem3184 152).trans rfl)).2
  have i153 := (intAt?_of_rd_int ((rd_paramMem3184 153).trans rfl)).2
  have i154 := (intAt?_of_rd_int ((rd_paramMem3184 154).trans rfl)).2
  have i156 := (intAt?_of_rd_int ((rd_paramMem3184 156).trans rfl)).2
  have hs_bm1 : "blockm_divmod" ++ ".divisor" = "blockm_divmod.divisor" := rfl
  have hs_bm2 : "blockm_divmod" ++ ".multiplier" = "blockm_divmod.multiplier" := rfl
  have hs_bm3 : "blockm_divmod" ++ ".shift_right" = "blockm_divmod.shift_right" := rfl
  have hs_bn1 : "blockn_divmod" ++ ".divisor" = "blockn_divmod.divisor" := rfl
  have hs_bn2 : "blockn_divmod" ++ ".multiplier" = "blockn_divmod.multiplier" := rfl
  have hs_bn3 : "blockn_divmod" ++ ".shift_right" = "blockn_divmod.shift_right" := rfl
  dsimp only [MemSpec.of, memSpec, LoweredSpec.of, prepare_varlen_num_blocks_kernel_spec,
    Spec.Lowering.lower, sz3184, s3184, i3184, L3184]
  refine ⟨?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
            fun b => ⟨by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at],
                      by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at],
                      by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at, numNBlocks]⟩,
            fun _ => ⟨by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at, numMBlocks, numNBlocks],
                      by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at, blocksPerSm, numMBlocks, numNBlocks],
                      fun b => by simp [GetElem.getElem, Spec.Shape.getElem_eq_at, Spec.Shape.at, blocksPerSm, numMBlocks, numNBlocks]⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_⟩
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3184,
        signedBits, i0, i16, i40]
    · dsimp (config := { instances := true }) only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.of,
        Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
      rw [Spec.Lowering.Tolerance.holds_none]
      rintro ⟨⟨b_v, _⟩, ⟨⟩⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3184,
        signedBits, i4, i8, i24, i32, i48, i56]
    all_goals
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, L3184, signedBits,
        Layout.Expr.fastDivmod, hs_bm1, hs_bm2, hs_bm3, hs_bn1, hs_bn2, hs_bn3,
        i0, i4, i8, i16, i24, i32, i40, i48, i56, i64, i68, i72, i76, i80, i84, i88, i92,
        i96, i100, i104, i112, i120, i128, i136, i144, i152, i153, i154, i156]
      try decide

/-! ## 2. Exact Runtime Oracle Matching All Earlier Cuts (`site < 183`) & Division-by-Zero Disproof -/

private def rv3184 : RunVal ℝ := {
  cuts := fun site _ _ => if site = 85 then 1 else 0
}

private def env3184 (t : Nat) : Var → Option ℤ
  | .tid => some (t : ℤ)
  | .sreg .ctaidX | .sreg .ctaidY | .sreg .ctaidZ => some 0
  | .sreg .nctaidX | .sreg .nctaidY | .sreg .nctaidZ => some 1
  | .param off w =>
    match off, w with
    | 0, .w32 => some 1 | 4, .w32 => some 0 | 8, .w32 => some 0
    | 16, .w64 => some 0 | 24, .w64 => some 0 | 32, .w64 => some 0
    | 40, .w64 => some 0 | 48, .w64 => some 0 | 56, .w64 => some 0
    | 64, .w32 => some 1 | 68, .w32 => some 1 | 72, .w32 => some 1
    | 76, .w32 => some 1 | 80, .w32 => some 2 | 84, .w32 => some 64
    | 88, .w32 => some 2147483648 | 92, .w32 => some 5 | 96, .w32 => some 64
    | 100, .w32 => some 2147483648 | 104, .w32 => some 5 | 154, .w8 => some 0
    | _, _ => none
  | _ => none

private theorem evalVal_3184 (t : Nat) {u : SymTerm} {z : ℤ}
    (hev : u.eval (env3184 t) = some z) :
    u.evalVal (withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t)) Mem.empty = some (.int z) := by
  refine SymTerm.evalVal_of_eval Mem.empty ?_ (fun _ _ _ h => by simp [env3184] at h) u hev
  intro v z' hv
  cases v with
  | tid => simp [env3184] at hv; subst hv; rfl
  | sreg r =>
    cases r <;> simp [env3184] at hv <;> (subst hv; rfl)
  | param off w =>
    dsimp only [env3184] at hv
    split at hv <;> simp only [Option.some.injEq, reduceCtorEq] at hv <;>
      (subst hv; exact load_of_rd_some ((rd_paramMem3184 _).trans rfl))
  | _ => simp [env3184] at hv

private theorem evalRunVal_3184 (t : Nat) {u : SymTerm} {z : ℤ}
    (hno : hasRunExt u = false) (hev : u.eval (env3184 t) = some z) :
    evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty u = some (.int z) := by
  rw [evalRunVal_eq_evalVal rv3184 Mem.empty u _ hno]
  exact evalVal_3184 t hev

private theorem evalRunVal_pnot0 {env : Var → Option (Val ℝ)} {a : SymTerm}
    (ha : evalRunVal rv3184 env Mem.empty a = some (.int 0)) :
    evalRunVal rv3184 env Mem.empty (.app1 .pnot a) = some (.int 1) := by
  simp [evalRunVal, ha, Fn1.evalVal, Fn1.isData, Fn1.eval, Val.bits?]

private theorem evalRunVal_pnot1 {env : Var → Option (Val ℝ)} {a : SymTerm}
    (ha : evalRunVal rv3184 env Mem.empty a = some (.int 1)) :
    evalRunVal rv3184 env Mem.empty (.app1 .pnot a) = some (.int 0) := by
  simp [evalRunVal, ha, Fn1.evalVal, Fn1.isData, Fn1.eval, Val.bits?]

private theorem evalRunVal_or00 {env : Var → Option (Val ℝ)} {a b : SymTerm}
    (ha : evalRunVal rv3184 env Mem.empty a = some (.int 0))
    (hb : evalRunVal rv3184 env Mem.empty b = some (.int 0)) :
    evalRunVal rv3184 env Mem.empty (.app2 (.pbin .or) a b) = some (.int 0) := by
  simp only [evalRunVal, ha, hb]; rfl

private theorem evalRunVal_or_left1 {env : Var → Option (Val ℝ)} {a b : SymTerm}
    (ha : evalRunVal rv3184 env Mem.empty a = some (.int 1)) :
    evalRunVal rv3184 env Mem.empty (.app2 (.pbin .or) a b) = some (.int 1) := by
  simp only [evalRunVal, ha]

private theorem evalRunVal_or_01 {env : Var → Option (Val ℝ)} {a b : SymTerm}
    (ha : evalRunVal rv3184 env Mem.empty a = some (.int 0))
    (hb : evalRunVal rv3184 env Mem.empty b = some (.int 1)) :
    evalRunVal rv3184 env Mem.empty (.app2 (.pbin .or) a b) = some (.int 1) := by
  simp only [evalRunVal, ha, hb]; rfl

private theorem evalRunVal_and10 {env : Var → Option (Val ℝ)} {a b : SymTerm}
    (ha : evalRunVal rv3184 env Mem.empty a = some (.int 1))
    (hb : evalRunVal rv3184 env Mem.empty b = some (.int 0)) :
    evalRunVal rv3184 env Mem.empty (.app2 (.pbin .and) a b) = some (.int 0) := by
  simp only [evalRunVal, ha, hb]; rfl

private theorem eval_t31 (t : Nat) :
    evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
      FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_31 = some (.int 1) := by
  have ha : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
      (SymTerm.app2 (Fn2.setp Cmp.gt { basic := Basic.s, width := Width.w32 })
        (SymTerm.var (Var.sreg SReg.nctaidX)) (SymTerm.const 1)) = some (.int 0) :=
    evalRunVal_3184 t rfl rfl
  have hb : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
      (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w32 })
        (SymTerm.var (Var.param 80 Width.w32)) (SymTerm.const 1)) = some (.int 0) :=
    evalRunVal_3184 t rfl rfl
  rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_31,
      FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_8]
  exact evalRunVal_pnot0 (evalRunVal_or00 ha hb)

private theorem eval_t6_false_of_pos {t : Nat} (ht1 : 1 ≤ t) (ht32 : t < 32) :
    evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
      FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_6 = some (.int 0) := by
  have ht_cases : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
      t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨
      t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨
      t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 := by omega
  rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_6,
        FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_5]
    exact evalRunVal_pnot1 (by
      first
      | exact evalRunVal_or_left1 (evalRunVal_3184 _ rfl rfl)
      | exact evalRunVal_or_01 (evalRunVal_3184 _ rfl rfl) (evalRunVal_3184 _ rfl rfl))

set_option maxHeartbeats 8000000 in
private theorem eval_earlier_cuts (cl' : CutLineSummary) (hcl' : cl' ∈ structSummary.cutLines)
    (hlt : cl'.site < 183) :
    structSummary.CutLineBodyHoldsRV L3184 Mem.empty rv3184 cl' ∧
    structSummary.CutValMatchesCutRV L3184 Mem.empty rv3184 cl' := by
  have hmem : cl' = summary.cutLines[0] ∨ cl' = summary.cutLines[1] ∨
      cl' = summary.cutLines[2] ∨ cl' = summary.cutLines[3] := by
    have hcl : structSummary.cutLines =
        [summary.cutLines[0], summary.cutLines[1], summary.cutLines[2],
         summary.cutLines[3], summary.cutLines[4], summary.cutLines[5]] := rfl
    rw [hcl] at hcl'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
    rcases hcl' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · simp [summary] at hlt
    · simp [summary] at hlt
  have hloop_none : ∀ s, structSummary.loopAt s = none := fun _ => rfl
  have hgrid_cid : ∀ cid t, InGrid L3184 structSummary.ntid cid t → cid = ⟨0, 0, 0⟩ ∧ t < 32 := by
    rintro ⟨cx, cy, cz⟩ t ⟨hcx, hcy, hcz, ht⟩
    have hnt : structSummary.ntid = 32 := rfl
    rw [hnt] at ht
    change cx < 1 at hcx; change cy < 1 at hcy; change cz < 1 at hcz
    have hx0 : cx = 0 := by omega
    have hy0 : cy = 0 := by omega
    have hz0 : cz = 0 := by omega
    subst hx0; subst hy0; subst hz0; exact ⟨rfl, ht⟩
  rcases hmem with rfl | rfl | rfl | rfl
  · -- site 71: param 16 = 0 → runs = 0
    constructor <;> (
      intro cid t hgrid hruns
      obtain ⟨rfl, _⟩ := hgrid_cid cid t hgrid
      have h18 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_18 = some (.int 1) :=
        evalRunVal_3184 t rfl rfl
      have h19 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_19 = some (.int 1) :=
        evalRunVal_3184 t rfl rfl
      have h0 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          (SymTerm.app2 (Fn2.pbin PBin.and)
            FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_18
            (SymTerm.app1 Fn1.pnot FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_19)) =
          some (.int 0) :=
        evalRunVal_and10 h18 (evalRunVal_pnot1 h19)
      change evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          (SymTerm.app2 (Fn2.pbin PBin.and)
            FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_18
            (SymTerm.app1 Fn1.pnot FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_19)) =
          some (.int 1) at hruns
      rw [h0] at hruns; cases hruns)
  · -- site 85: runs only at cid = ⟨0,0,0⟩, tid = 0, raw = 1 = rv3184.cuts 85 0 0
    have htid0 : ∀ cid t, InGrid L3184 structSummary.ntid cid t →
        HoldsInRV rv3184 (threadEnv L3184 cid t) Mem.empty (summary.cutLines[1]).runs →
        cid = ⟨0, 0, 0⟩ ∧ t = 0 := by
      intro cid t hgrid hruns
      obtain ⟨rfl, ht32⟩ := hgrid_cid cid t hgrid
      refine ⟨rfl, ?_⟩
      by_contra hne
      have h0 := eval_t6_false_of_pos (by omega) ht32
      change evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_6 = some (.int 1) at hruns
      rw [h0] at hruns; cases hruns
    have hraw85 : evalIntRV rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty (summary.cutLines[1]).rawVals[0] = some 1 := by
      have hv := evalRunVal_3184 0 (u := (summary.cutLines[1]).rawVals[0]) rfl rfl
      simp [evalIntRV, hv]; decide
    constructor
    · intro cid t hgrid hruns iter _
      obtain ⟨rfl, rfl⟩ := htid0 cid t hgrid hruns
      rw [hloop_none]; dsimp only [LoopSummary.envAt]
      refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
      · have hraw_eq : raw = (summary.cutLines[1]).rawVals[0] := by simpa [summary] using hraw
        subst hraw_eq; exact ⟨1, hraw85, by decide, by decide⟩
      · have hh_eq : h = .const 1 := by simpa [summary] using hh
        subst hh_eq; rfl
    · intro cid t hgrid hruns iter _
      obtain ⟨rfl, rfl⟩ := htid0 cid t hgrid hruns
      dsimp only [StructuralSummary.CutValMatchesCutRV, LoopSummary.envAt]
      rw [hloop_none]
      intro cta tid _ _
      exact ⟨(summary.cutLines[1]).rawVals[0], by simp [summary], by simpa [rv3184] using hraw85⟩
  · -- site 140: runs only at cid = ⟨0,0,0⟩, tid = 0, raw = 0 = rv3184.cuts 140 0 0
    have htid0 : ∀ cid t, InGrid L3184 structSummary.ntid cid t →
        HoldsInRV rv3184 (threadEnv L3184 cid t) Mem.empty (summary.cutLines[2]).runs →
        cid = ⟨0, 0, 0⟩ ∧ t = 0 := by
      intro cid t hgrid hruns
      obtain ⟨rfl, ht32⟩ := hgrid_cid cid t hgrid
      refine ⟨rfl, ?_⟩
      by_contra hne
      have h0 := eval_t6_false_of_pos (by omega) ht32
      change evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_6 = some (.int 1) at hruns
      rw [h0] at hruns; cases hruns
    have hraw140 : evalIntRV rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty (summary.cutLines[2]).rawVals[0] = some 0 := by
      have hor : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
          (SymTerm.app2 (Fn2.pbin PBin.or)
            (SymTerm.app2 (Fn2.setp Cmp.eq { basic := Basic.s, width := Width.w64 })
              (SymTerm.var (Var.param 56 Width.w64)) (SymTerm.const 0))
            FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_4) = some (.int 1) :=
        evalRunVal_or_left1 (evalRunVal_3184 0 rfl rfl)
      have h56  : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 56 Width.w64) = some (.int 0) := load_of_rd_some ((rd_paramMem3184 56).trans rfl)
      have h96  : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 96 Width.w32) = some (.int 64) := load_of_rd_some ((rd_paramMem3184 96).trans rfl)
      have h48  : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 48 Width.w64) = some (.int 0) := load_of_rd_some ((rd_paramMem3184 48).trans rfl)
      have h24  : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 24 Width.w64) = some (.int 0) := load_of_rd_some ((rd_paramMem3184 24).trans rfl)
      have h4   : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 4 Width.w32) = some (.int 0) := load_of_rd_some ((rd_paramMem3184 4).trans rfl)
      have h32  : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 32 Width.w64) = some (.int 0) := load_of_rd_some ((rd_paramMem3184 32).trans rfl)
      have h8   : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 8 Width.w32) = some (.int 0) := load_of_rd_some ((rd_paramMem3184 8).trans rfl)
      have h100 : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 100 Width.w32) = some (.int 2147483648) := load_of_rd_some ((rd_paramMem3184 100).trans rfl)
      have h104 : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 104 Width.w32) = some (.int 5) := load_of_rd_some ((rd_paramMem3184 104).trans rfl)
      have ht29 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
          FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_29 = some (.int 63) := by
        rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_29]
        simp only [evalRunVal, h56, h96, h48, h24, h4, h32, h8, Bind.bind, Option.bind_some]
        simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, Val.bits?, toSigned, Width.bits]
      have h140_val : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty (summary.cutLines[2]).rawVals[0] = some (.int 0) := by
        simp only [summary, List.getElem_cons_succ, List.getElem_cons_zero]
        simp only [evalRunVal, ht29, h96, h100, h104, Bind.bind, Option.bind_some]
        simp [Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, Val.bits?, toSigned, Width.bits]
      simp [evalIntRV, h140_val]
    constructor
    · intro cid t hgrid hruns iter _
      obtain ⟨rfl, rfl⟩ := htid0 cid t hgrid hruns
      rw [hloop_none]; dsimp only [LoopSummary.envAt]
      refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
      · have hraw_eq : raw = (summary.cutLines[2]).rawVals[0] := by simpa [summary] using hraw
        subst hraw_eq; exact ⟨0, hraw140, by decide, by decide⟩
      · have hh_eq : h = .const 1 := by simpa [summary] using hh
        subst hh_eq; rfl
    · intro cid t hgrid hruns iter _
      obtain ⟨rfl, rfl⟩ := htid0 cid t hgrid hruns
      dsimp only [StructuralSummary.CutValMatchesCutRV, LoopSummary.envAt]
      rw [hloop_none]
      intro cta tid _ _
      exact ⟨(summary.cutLines[2]).rawVals[0], by simp [summary], by simpa [rv3184] using hraw140⟩
  · -- site 170: total_blocks reduction over 31 lanes = 0 * 1 = 0 = rv3184.cuts 170 0 0
    have hraw170 : ∀ t, evalIntRV rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty (summary.cutLines[3]).rawVals[0] = some 0 := by
      intro t
      have ht31 := eval_t31 t
      have ht9 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_9 = some (.int 0) :=
        evalRunVal_3184 t rfl rfl
      have h32 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_32 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h33 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_33 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h34 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_34 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h35 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_35 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h36 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_36 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h37 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_37 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h38 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_38 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h39 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_39 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h40 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_40 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h41 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_41 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h42 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_42 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h43 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_43 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h44 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_44 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h45 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_45 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h46 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_46 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h47 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_47 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h48 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_48 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h49 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_49 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h50 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_50 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h51 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_51 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h52 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_52 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h53 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_53 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h54 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_54 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h55 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_55 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h56 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_56 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h57 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_57 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h58 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_58 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h59 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_59 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h60 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_60 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h61 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_61 = some (.int 1) := evalRunVal_3184 t rfl rfl
      have h62 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_62 = some (.int 0) := evalRunVal_3184 t rfl rfl
      have hcut85 : ∀ k : ℤ, evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          (SymTerm.app2 (Fn2.cutValue 85 Width.w32)
            FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_9 (SymTerm.const k)) =
          some (.int 1) := by
        intro k; simp only [evalRunVal, ht9, Option.bind_some]; rfl
      have hcut140 : ∀ k : ℤ, evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty
          (SymTerm.app2 (Fn2.cutValue 140 Width.w32)
            FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_9 (SymTerm.const k)) =
          some (.int 0) := by
        intro k; simp only [evalRunVal, ht9, Option.bind_some]; rfl
      have h170_val : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ t) Mem.empty (summary.cutLines[3]).rawVals[0] = some (.int 0) := by
        simp only [summary, List.getElem_cons_succ, List.getElem_cons_zero]
        simp only [evalRunVal, ht31, ht9,
          h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47,
          h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58, h59, h60, h61, h62,
          Bind.bind, Option.bind_some, ↓reduceIte]
        simp [withRunVal, rv3184, Fn2.evalVal, Fn2.isData, Fn2.eval, IBin.eval, ITy.read, Val.bits?, toSigned, Width.bits]
      simp [evalIntRV, h170_val]
    constructor
    · intro cid t hgrid _ iter _
      obtain ⟨rfl, _⟩ := hgrid_cid cid t hgrid
      rw [hloop_none]; dsimp only [LoopSummary.envAt]
      refine ⟨fun _ raw hraw => ?_, fun h hh => ?_⟩
      · have hraw_eq : raw = (summary.cutLines[3]).rawVals[0] := by simpa [summary] using hraw
        subst hraw_eq; exact ⟨0, hraw170 t, by decide, by decide⟩
      · have hh_eq : h = .const 1 := by simpa [summary] using hh
        subst hh_eq; rfl
    · intro cid t hgrid _ iter _
      obtain ⟨rfl, _⟩ := hgrid_cid cid t hgrid
      dsimp only [StructuralSummary.CutValMatchesCutRV, LoopSummary.envAt]
      rw [hloop_none]
      intro cta tid _ _
      exact ⟨(summary.cutLines[3]).rawVals[0], by simp [summary], by simpa [rv3184] using hraw170 t⟩

set_option maxHeartbeats 8000000 in
private theorem eval_t64_zero :
    evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
      FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_64 = some (.int 0) := by
  have ht9 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
      FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_9 = some (.int 0) :=
    evalRunVal_3184 0 rfl rfl
  have ht30 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
      FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_30 = some (.int 0) := by
    rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_30]
    simp only [evalRunVal, ht9, Bind.bind, Option.bind_some]
    rfl
  have hp68 : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 68 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMem3184 68).trans rfl)
  have hp76 : withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) (Var.param 76 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMem3184 76).trans rfl)
  have hcvt_int : ∀ (z : ℤ),
      Fn1.evalVal (𝕜 := ℝ) Mem.empty
        (Fn1.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
          (CTy.flt FTy.f32) (CTy.int true Width.w32) Width.w32 Width.w32)
        (.int z) = some (.num .fp32 ((toSigned .w32 z : ℝ) : ExtReal ℝ)) := by
    intro z
    simp [Fn1.evalVal, Fn1.isData, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
      withSome, Val.chop, Width.halves, Width.bits, Val.bits?, CTy.ity, ITy.widen, CTy.width,
      FTy.packed, FTy.fmt]
  have hmul0 : ∀ (b : Val ℝ) (x : ℝ),
      FP.ofVal (𝕜 := ℝ) .fp32 b = some (x : ExtReal ℝ) →
      Fn2.evalVal (withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0)) Mem.empty
        (Fn2.fbin FBin.mul { rnd := none, ftz := true, sat := false, approx := false, full := false } FTy.f32)
        (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) b = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
    intro b x hbx
    have h10 : (1 : ℕ) ≠ 0 := by decide
    have h20 : (2 : ℕ) ≠ 0 := by decide
    have h11s : (1 : ℕ) - 1 = 0 := rfl
    simp only [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
      withSome, FP.exactLanes, FTy.packed, FP.elem, FTy.fmt,
      Bool.false_eq_true, h10, h20, h11s, ↓reduceIte,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [hbx]
    simp [FP.ofVal, FP.bin, FP.mul, PtxSem.Semantics.upd]
  have hdiv0 :
      Fn2.evalVal (withRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0)) Mem.empty
        (Fn2.fbin FBin.div { rnd := none, ftz := true, sat := false, approx := true, full := false } FTy.f32)
        (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) =
      some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
    simp [Fn2.evalVal, Fn2.isData, Fn2.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
      withSome, FP.exactLanes, FTy.packed, FP.elem, FTy.fmt, FP.ofVal, FP.bin, FP.div]
  have h11 : ∃ x : ℝ, FP.ofVal (𝕜 := ℝ) .fp32 (.int 1066192077) = some (x : ExtReal ℝ) := by
    refine ⟨((2 ^ 23 + 838861 : ℝ) * ((2 ^ 23 : ℝ)⁻¹)), ?_⟩
    simp [FP.ofVal, FP.ofBits, Numerics.FloatFormat.fp32, FloatBits.width, FP.negInf, FP.posInf,
      FloatBits.decode]
  obtain ⟨x11, hx11⟩ := h11
  have hceil0 :
      Fn1.evalVal (𝕜 := ℝ) Mem.empty
        (Fn1.cvtData (some IRnd.rp) { rnd := none, ftz := true, sat := false, approx := false, full := false }
          (CTy.flt FTy.f32) (CTy.flt FTy.f32) Width.w32 Width.w32)
        (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) = some (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) := by
    simp [Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
      withSome, Val.chop, Width.halves, Width.bits, CTy.ity, ITy.widen, CTy.width, FTy.packed, FTy.fmt,
      FP.scalar, FP.ofVal, FP.roundF, FP.roundInt, ExtReal.toReal?, Int.ceil_zero]
  have hrzi0 :
      Fn1.evalVal (𝕜 := ℝ) Mem.empty
        (Fn1.cvtData (some IRnd.rz) { rnd := none, ftz := true, sat := false, approx := false, full := false }
          (CTy.int true Width.w32) (CTy.flt FTy.f32) Width.w32 Width.w32)
        (.num .fp32 ((0 : ℝ) : ExtReal ℝ)) = some (.int 0) := by
    simp [Fn1.evalVal, Fn1.instr, Scratch.run, exec, Scratch.thread, Scratch.regs, Scratch.r,
      Thread.eval, Thread.set, Thread.next, RegFile.get, RegFile.set, PtxSem.Semantics.upd,
      withSome, Val.chop, Width.halves, Width.bits, CTy.ity, ITy.widen, CTy.width, FTy.packed, FTy.fmt,
      FP.scalar, FP.ofVal, FP.toInt, FP.roundInt, ExtReal.toReal?, Int.floor_zero]
  have h0_s : (toSigned .w32 0 : ℝ) = 0 := by norm_num [toSigned, Width.bits]
  have h1_s : (toSigned .w32 1 : ℝ) = 1 := by norm_num [toSigned, Width.bits]
  rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_64]
  simp only [evalRunVal, ht30, hp68, hp76, Bind.bind, Option.bind_some, hcvt_int, h0_s, h1_s]
  rw [hmul0 (.int 1066192077) x11 hx11]
  simp only [Bind.bind, Option.bind_some]
  rw [hmul0 (.num .fp32 ((1 : ℝ) : ExtReal ℝ)) 1 (by simp [FP.ofVal])]
  simp only [Bind.bind, Option.bind_some, hdiv0, hceil0, hrzi0]

set_option maxHeartbeats 8000000 in
/-- Formal disproof of unconditional DAG cut well-definedness (`CutLineHoldsAtRV`) on the unmodified
`prepare_varlen_num_blocks_kernel_spec` (`FA3/#3184`): when `B = 1`, `seqlen_q = [1]`,
`seqlen_k = [0]`, and `num_splits_static = 2`, every precondition and every earlier cut (`site < 183`)
holds with `total_blocks = 0`, causing `blocks_per_sm = 0` and PTX `div.s32(_, 0) = none` at site 183. -/
theorem not_cuts_hold_issue3184 :
    ¬ (∀ (L : Launch ℝ) (M₀ : Mem ℝ) (sz : Sizes) (s : (memSpec (𝕜 := ℝ)).State sz)
         (i : (memSpec (𝕜 := ℝ)).In sz) (rv : RunVal ℝ),
         structSummary.LaunchFits (memSpec (𝕜 := ℝ)).block L →
         MemIntFits M₀ →
         (memSpec (𝕜 := ℝ)).Specialized L →
         (LoweredSpec.of ((memSpec (𝕜 := ℝ)).spec sz) params binding L).pre s i M₀ →
         ∀ cl ∈ structSummary.cutLines, structSummary.CutLineHoldsAtRV L M₀ rv cl) := by
  intro hAll
  have hS : (memSpec (𝕜 := ℝ)).Specialized L3184 := fun _ hd => nomatch hd
  have hcl_mem : summary.cutLines[4] ∈ structSummary.cutLines := by
    change summary.cutLines[4] ∈ summary.cutLines
    exact List.getElem_mem (by decide)
  have h183 := hAll L3184 Mem.empty sz3184 s3184 i3184 rv3184
    launchFits_L3184 memIntFits_empty hS pre_3184 (summary.cutLines[4]) hcl_mem
  have hbody := h183 eval_earlier_cuts
  have hgrid : InGrid L3184 structSummary.ntid ⟨0, 0, 0⟩ 0 := by
    have hnt : structSummary.ntid = 32 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hruns : HoldsInRV rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty (summary.cutLines[4]).runs :=
    eval_t31 0
  have hloop : structSummary.loopAt (summary.cutLines[4]).site = none := rfl
  have ⟨hvals, _⟩ := hbody ⟨0, 0, 0⟩ 0 hgrid hruns 0 (by rw [hloop]; trivial)
  obtain ⟨z, hz, _, _⟩ := hvals rfl (summary.cutLines[4]).rawVals[0] (by simp [summary])
  rw [hloop] at hz; dsimp only [LoopSummary.envAt] at hz
  have hdiv_none : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
      (summary.cutLines[4]).rawVals[0] = none := by
    change evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
      (SymTerm.app2 (Fn2.ibin IBin.max { basic := Basic.s, width := Width.w32 })
        (SymTerm.app2 (Fn2.ibin IBin.min { basic := Basic.s, width := Width.w32 })
          (SymTerm.app2 (Fn2.ibin IBin.div { basic := Basic.s, width := Width.w32 })
            (SymTerm.app2 (Fn2.ibin IBin.add { basic := Basic.s, width := Width.w32 })
              FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_63
              FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_64)
            FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_64)
          (SymTerm.var (Var.param 80 Width.w32)))
        (SymTerm.const 1)) = none
    have ht9 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
        FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_9 = some (.int 0) :=
      evalRunVal_3184 0 rfl rfl
    have ht4 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
        FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_4 = some (.int 0) :=
      evalRunVal_3184 0 rfl rfl
    have ht0 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
        FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_0 = some (.int 0) :=
      evalRunVal_3184 0 rfl rfl
    have ht5 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
        FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_5 = some (.int 0) := by
      rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_5]
      dsimp only [evalRunVal]; rw [ht0, ht4]; rfl
    have ht10 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
        FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_10 = some (.int 0) := by
      rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_10]
      dsimp only [evalRunVal]; rw [ht9]; rfl
    have ht63 : evalRunVal rv3184 (threadEnv L3184 ⟨0, 0, 0⟩ 0) Mem.empty
        FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_63 = some (.int 4294967295) := by
      rw [FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_63,
          FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Functional.t_11]
      simp only [evalRunVal, ht5, ht10, Bind.bind, Option.bind_some]; rfl
    simp only [evalRunVal, ht63, eval_t64_zero, Bind.bind, Option.bind_some]; rfl
  simp [evalIntRV, hdiv_none] at hz

#print axioms not_cuts_hold_issue3184

end FA_3.prepare_varlen_num_blocks_kernel.«0ff0e8b95b».Disproof
