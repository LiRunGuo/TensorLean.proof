import FA3.FlashAttnFwdCombine.sm90_6f43da42e4.Internal.Disproof.Summary
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`FA3/#3104`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `sorryAx`, zero `native_decide`) formal
disproof of `OneWriterWithRV` on `FlashAttnFwdCombine` (`6f43da42e4`, `Varlen = true`,
`kBlockM = 16`, `kBlockK = 64`, `kMaxSplits = 16`, `fp32`).

## Bug Witness (`FA3/#3104`)
In `flash_fwd_combine_launch_template.h:71`, `Varlen` is instantiated whenever
`params.cu_seqlens_q || params.seqused_q`. When `seqused_q` is provided **without** `cu_seqlens_q`
(`cu_seqlens == 0`, `seqused != 0`), the host still passes `Varlen = true` (`batch_stride = 0`),
and inside the PTX kernel `t9` (`params.cu_seqlens == 0`) evaluates to `1`, forcing the batch
offset `t64 = selp(t9, 0, cu_seqlens[b])` to `0` for **every** batch `b`.

With `B = 2, H = 1, Dv = 4, numSplits = 2, seqused = [1, 1], algo = 0`:
- CTA `⟨0, 0, 0⟩`, `tid = 0` (`b = 0`) executes `W[0]` (`site 576`, `softmax_lse`) at address
  `ptr_LSE + 0 = 16384` for in-shape index `[0, 0, 0]`.
- CTA `⟨0, 0, 1⟩`, `tid = 0` (`b = 1`) ALSO executes `W[0]` (`site 576`, `softmax_lse`) at the
  **exact same address `16384`** for distinct in-shape index `[1, 0, 0]`.

This refutes `summary.OneWriterWithRV` (cross-CTA write-write data race / batch-0 overwrite).
Note: `origin/main` subsequently added the spec guard `{ holds := if Varlen then (if params.cu_seqlens ≠ 0 then 1 else 0) else 1 }`
at `flash_fwd_combine_kernel.lean:177` specifically to exclude `FA3/#3104` when proving the
non-buggy configurations; this disproof targets the unpatched host launch directly.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.Disproof
open _ZN7cutlass13device_kernelIN5flash19FlashAttnFwdCombineIN4cute5tupleIJNS3_1CILi16EEENS5_ILi64EEEEEELi4ELi256ELi1ELb0ELb1EffNS_4arch4Sm90EEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel (FlashAttnFwdCombine_spec)
open FA_3.FlashAttnFwdCombine.«6f43da42e4».Disproof (summary)

namespace FA_3.FlashAttnFwdCombine.«6f43da42e4».Disproof

private def paramList3104 : List (Addr × Cell ℝ) := [
  (0,   ⟨.w32, .int 2⟩),           -- params.b = 2
  (8,   ⟨.w64, .int 4096⟩),        -- ptr_O_partial = 4096
  (16,  ⟨.w32, .int 2⟩),           -- shape_O_partial[0] = 2
  (20,  ⟨.w32, .int 4⟩),           -- shape_O_partial[1] = Dv = 4
  (24,  ⟨.w32, .int 2⟩),           -- shape_O_partial[2] = numSplits = 2
  (28,  ⟨.w32, .int 1⟩),           -- shape_O_partial[3] = H = 1
  (32,  ⟨.w32, .int 2⟩),           -- shape_O_partial[4] = B = 2
  (40,  ⟨.w64, .int 4⟩),           -- stride_O_partial[0] = 4
  (48,  ⟨.w64, .int 0⟩),           -- stride_O_partial[2] = 0
  (56,  ⟨.w64, .int 0⟩),           -- stride_O_partial[3] = 0
  (64,  ⟨.w64, .int 0⟩),           -- stride_O_partial[4] = 0
  (72,  ⟨.w64, .int 8192⟩),        -- ptr_LSE_partial = 8192
  (80,  ⟨.w32, .int 2⟩),           -- shape_LSE_partial[0] = 2
  (84,  ⟨.w32, .int 2⟩),           -- shape_LSE_partial[1] = numSplits = 2
  (88,  ⟨.w32, .int 1⟩),           -- shape_LSE_partial[2] = H = 1
  (92,  ⟨.w32, .int 2⟩),           -- shape_LSE_partial[3] = B = 2
  (96,  ⟨.w64, .int 0⟩),           -- stride_LSE_partial[1] = 0
  (104, ⟨.w64, .int 0⟩),           -- stride_LSE_partial[2] = 0
  (112, ⟨.w64, .int 0⟩),           -- stride_LSE_partial[3] = 0
  (120, ⟨.w64, .int 12288⟩),       -- ptr_O = 12288
  (128, ⟨.w64, .int 4⟩),           -- stride_O[0] = 4
  (136, ⟨.w64, .int 0⟩),           -- stride_O[2] = 0
  (144, ⟨.w64, .int 0⟩),           -- stride_O[3] = 0
  (152, ⟨.w64, .int 16384⟩),       -- ptr_LSE = 16384
  (160, ⟨.w64, .int 2⟩),           -- stride_LSE[1] = 2
  (168, ⟨.w64, .int 0⟩),           -- stride_LSE[2] = 0
  (176, ⟨.w32, .int 2⟩),           -- seqlen_divmod.divisor = 2
  (180, ⟨.w32, .int 2147483648⟩),  -- seqlen_divmod.multiplier
  (184, ⟨.w32, .int 0⟩),           -- seqlen_divmod.shift_right = 0
  (188, ⟨.w32, .int 1⟩),           -- head_divmod.divisor = 1
  (192, ⟨.w32, .int 0⟩),           -- head_divmod.multiplier = 0
  (196, ⟨.w32, .int 0⟩),           -- head_divmod.shift_right = 0
  (200, ⟨.w64, .int 0⟩),           -- params.cu_seqlens = NULL!
  (208, ⟨.w64, .int 1024⟩),        -- params.seqused = 1024 (non-NULL!)
  (216, ⟨.w64, .int 0⟩),           -- num_splits_dynamic_ptr = 0
  (224, ⟨.w64, .int 0⟩),           -- varlen_batch_idx_ptr = 0
  (232, ⟨.w64, .int 0⟩),           -- semaphore_to_reset = 0
  (240, ⟨.w32, .int 2⟩),           -- scheduler_params.b = 2
  (244, ⟨.w32, .int 1⟩),           -- scheduler_params.num_heads = 1
  (248, ⟨.w32, .int 1⟩),           -- scheduler_params.num_heads_kv = 1
  (252, ⟨.w8,  .int 0⟩),           -- scheduler_params.pack_gqa = 0
  (256, ⟨.w64, .int 0⟩),           -- scheduler_params.cu_seqlens_q = 0
  (264, ⟨.w64, .int 1024⟩),        -- scheduler_params.seqused_q = 1024
  (272, ⟨.w64, .int 0⟩),           -- scheduler_params.prepare_seqlen_q_ptr = 0
  (280, ⟨.w64, .int 0⟩),           -- scheduler_params.varlen_batch_idx_ptr = 0
  (288, ⟨.w32, .int 0⟩)            -- scheduler_params.algo = 0 (STANDARD)
]

private def paramMem3104 : Mem ℝ := writeParams paramList3104

private theorem rd_paramMem3104 (a : Addr) :
    paramMem3104.rd a = paramList3104.lookup a :=
  rd_writeParams_lookup paramList3104 a

private def L3104 : Launch ℝ := {
  param := paramMem3104
  nctaid := ⟨1, 1, 2⟩
  ntid := some ⟨256, 1, 1⟩
}

private def memCells3104 : List (Addr × Cell ℝ) := [
  (1024, ⟨.w32, .int 1⟩),  -- seqused[0] = 1
  (1028, ⟨.w32, .int 1⟩)   -- seqused[1] = 1
]

private def M3104 : Mem ℝ := writeParams memCells3104

private theorem rd_M3104 (a : Addr) :
    M3104.rd a = memCells3104.lookup a :=
  rd_writeParams_lookup memCells3104 a

private def sz3104 : Sizes :=
  { B := 2, H := 1, Dv := 4, seqlen_q := fun _ => 1, numSplits := fun _ => 2 }

private def s3104 : (memSpec (𝕜 := ℝ)).State sz3104 :=
  { o := fun _ _ _ _ => (0 : ℝ), softmax_lse := fun _ _ _ => ((0 : ℝ) : WithBot ℝ) }

private def i3104 : (memSpec (𝕜 := ℝ)).In sz3104 :=
  { oaccum := fun _ _ _ _ _ => (0 : ℝ), softmax_lseaccum := fun _ _ _ _ => ((0 : ℝ) : WithBot ℝ) }

/-- Concrete `RunVal` where the seqlen cuts (`site 203` and `site 562`) equal `1` (matching `seqused[b] = 1`). -/
private def rv3104 : RunVal ℝ := {
  cuts := fun s _ _ => if s == 203 || s == 562 then 1 else 0
}

private theorem launchFits_L3104 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3104 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_⟩
  intro p hp
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Or.inl (paramFits_of_rd_int ((rd_paramMem3104 _).trans rfl) (by decide) (by decide))

private def env3104Params : List (Nat × Width × ℤ) := [
  (0,   .w32, 2),
  (80,  .w32, 2),
  (84,  .w32, 2),
  (88,  .w32, 1),
  (152, .w64, 16384),
  (160, .w64, 2),
  (200, .w64, 0),
  (208, .w64, 1024),
  (216, .w64, 0),
  (224, .w64, 0),
  (288, .w32, 0)
]

private def env3104 (bz : Nat) : Var → Option ℤ
  | .tid => some 0
  | .sreg .ctaidX => some 0
  | .sreg .ctaidY => some 0
  | .sreg .ctaidZ => some (bz : ℤ)
  | .sreg .tidX => some 0
  | .sreg .laneid => some 0
  | .param off w => (env3104Params.find? fun p => p.1 == off && p.2.1 == w).map (·.2.2)
  | .initCell a w => if (a == 1024 || a == 1028) && w == .w32 then some 1 else none
  | .cutAt s _ _ => some (if s == 203 || s == 562 then 1 else 0)
  | _ => none

private theorem evalVal_eq_of_no_initCell
    {e₁ e₂ : Var → Option (Val ℝ)} {M : Mem ℝ}
    (heq : ∀ v, (∀ a w, v ≠ .initCell a w) → e₁ v = e₂ v) :
    ∀ u, hasInitCellVar u = false → u.evalVal e₁ M = u.evalVal e₂ M
  | .const _, _ => rfl
  | .unknown, _ => rfl
  | .var v, h => by
    cases v with
    | initCell a w => simp [hasInitCellVar] at h
    | _ => exact heq _ (fun _ _ hc => by cases hc)
  | .app1 f a, h => by
    simp only [hasInitCellVar] at h
    simp only [SymTerm.evalVal, evalVal_eq_of_no_initCell heq a h]
  | .app2 f a b, h => by
    simp only [hasInitCellVar, Bool.or_eq_false_iff] at h
    have ha := evalVal_eq_of_no_initCell (M := M) heq a h.1
    have hb := evalVal_eq_of_no_initCell (M := M) heq b h.2
    simp only [SymTerm.evalVal, ha, hb]
    cases a.evalVal e₂ M with
    | none => rfl
    | some va =>
      cases b.evalVal e₂ M with
      | none => rfl
      | some vb =>
        simp only [Bind.bind, Option.bind_some]
        cases f with
        | initElem t w =>
          cases va <;> cases vb <;> try rfl
          simp only [Fn2.evalVal, TensorRef.cell]
          cases t with
          | tmap a =>
            dsimp only
            rw [heq (.tmapBase a) (fun _ _ hc => by cases hc),
                heq (.tmapStride a 1) (fun _ _ hc => by cases hc)]
          | ptr p ss =>
            cases ss with
            | nil =>
              dsimp only
              rw [heq (.param p .w64) (fun _ _ hc => by cases hc)]
            | cons s1 ss1 =>
              cases ss1 with
              | nil => rfl
              | cons s2 ss2 =>
                cases ss2 with
                | nil =>
                  dsimp only
                  rw [heq (.param p .w64) (fun _ _ hc => by cases hc),
                      heq (.param s1 .w32) (fun _ _ hc => by cases hc),
                      heq (.param s2 .w32) (fun _ _ hc => by cases hc)]
                | cons _ _ => rfl
        | carried s c i =>
          cases va <;> cases vb <;> try rfl
          exact heq _ (fun _ _ hc => by cases hc)
        | cutValue s w =>
          cases va <;> cases vb <;> try rfl
          exact heq _ (fun _ _ hc => by cases hc)
        | readOf g s j =>
          cases va <;> cases vb <;> try rfl
          exact heq _ (fun _ _ hc => by cases hc)
        | _ => cases va <;> cases vb <;> rfl
  | .app3 f a b c, h => by
    cases f with
    | familyReadOf _ _ => simp [hasInitCellVar] at h
    | wgElemOf g s w =>
      simp only [hasInitCellVar, Bool.or_eq_false_iff] at h
      have ha := evalVal_eq_of_no_initCell (M := M) heq a h.1.1
      have hb := evalVal_eq_of_no_initCell (M := M) heq b h.1.2
      have hc := evalVal_eq_of_no_initCell (M := M) heq c h.2
      simp only [SymTerm.evalVal, ha, hb, hc]
      cases a.evalVal e₂ M <;> try rfl
      cases b.evalVal e₂ M <;> try rfl
      cases c.evalVal e₂ M <;> try rfl
      simp only [Bind.bind, Option.bind_some]
      rename_i va vb vc
      cases va <;> cases vb <;> cases vc <;> try rfl
      exact heq _ (fun _ _ hc => by cases hc)
    | reduce op k =>
      cases op with
      | msum | radd =>
        simp only [hasInitCellVar, Bool.or_eq_false_iff] at h
        have ha := evalVal_eq_of_no_initCell (M := M) heq a h.1.1
        have hb := evalVal_eq_of_no_initCell (M := M) heq b h.1.2
        simp only [SymTerm.evalVal, ha, hb]
        cases a.evalVal e₂ M <;> try rfl
        rename_i va; cases va <;> try rfl
        cases b.evalVal e₂ M <;> try rfl
        rename_i vb; cases vb <;> try rfl
        simp only [Bind.bind, Option.bind_some]
        congr 1
        · funext x y; cases x <;> cases y <;> rfl
        · apply List.map_congr_left; intro i _
          exact evalVal_eq_of_no_initCell (M := M)
            (fun v hv => by by_cases hvb : (v == Var.bound k) = true <;> simp [hvb, heq v hv]) c h.2
      | _ =>
        simp only [hasInitCellVar, Bool.or_eq_false_iff] at h
        have ha := evalVal_eq_of_no_initCell (M := M) heq a h.1.1
        have hb := evalVal_eq_of_no_initCell (M := M) heq b h.1.2
        have hc := evalVal_eq_of_no_initCell (M := M) heq c h.2
        simp only [SymTerm.evalVal, ha, hb, hc]
    | bfe _ | madLo _ | madWide _ | selp | prmt | ffma _ _ | ffmaMix _ _ _ | substHoles _ _ =>
      simp only [hasInitCellVar, Bool.or_eq_false_iff] at h
      have ha := evalVal_eq_of_no_initCell (M := M) heq a h.1.1
      have hb := evalVal_eq_of_no_initCell (M := M) heq b h.1.2
      have hc := evalVal_eq_of_no_initCell (M := M) heq c h.2
      simp only [SymTerm.evalVal, ha, hb, hc]

private theorem evalRunVal_3104 (bz : Nat) (hbz : bz = 0 ∨ bz = 1) {u : SymTerm} {z : ℤ}
    (hno : hasRunExt u = false)
    (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (env3104 bz) = some z) :
    evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, bz⟩ 0) M3104 u = some (.int z) := by
  rw [evalRunVal_eq_evalVal rv3104 M3104 u (threadEnv L3104 ⟨0, 0, bz⟩ 0) hno]
  let envBase := withRunVal rv3104 (threadEnv L3104 ⟨0, 0, bz⟩ 0)
  let envV' : Var → Option (Val ℝ) := fun v =>
    match v with
    | .initCell a w => (env3104 bz (.initCell a w)).map .int
    | _ => envBase v
  have hagrees : ∀ (v : Var) (z' : ℤ), env3104 bz v = some z' → envV' v = some (.int z') := by
    intro v z' hv
    cases v with
    | tid => simp [env3104] at hv; subst hv; rfl
    | sreg r =>
      cases r <;> simp [env3104] at hv <;> (subst hv; rfl)
    | param off w =>
      dsimp only [env3104] at hv
      obtain ⟨p, hfind, rfl⟩ := Option.map_eq_some_iff.mp hv
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hbeq
      obtain ⟨rfl, rfl⟩ := hbeq
      simp [env3104Params] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;>
        (subst h; exact load_of_rd_some ((rd_paramMem3104 _).trans rfl))
    | initCell a w => dsimp only [envV']; rw [hv]; rfl
    | cutAt s a t =>
      simp only [env3104, Option.some.injEq] at hv; subst hv
      rfl
    | _ => simp [env3104] at hv
  have hcell_ok : ∀ (a : ℤ) (w : Width) (z' : ℤ),
      env3104 bz (.initCell a w) = some z' → 0 ≤ a ∧ M3104.load a.toNat w = some (.int z') := by
    intro a w z' hv
    dsimp only [env3104] at hv
    split_ifs at hv with hc
    simp only [Option.some.injEq] at hv; subst hv
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨rfl | rfl, rfl⟩
    · exact ⟨by decide, load_of_rd_some ((rd_M3104 1024).trans rfl)⟩
    · exact ⟨by decide, load_of_rd_some ((rd_M3104 1028).trans rfl)⟩
  have hv := SymTerm.evalVal_of_eval M3104 hagrees hcell_ok u hev
  have heq : u.evalVal envV' M3104 = u.evalVal envBase M3104 :=
    evalVal_eq_of_no_initCell (fun v hne => by
      cases v with
      | initCell a w => exact absurd rfl (hne a w)
      | _ => rfl) u hnoInit
  rw [heq] at hv
  exact hv

private theorem evalRunVal_3104_b0 {u : SymTerm} {z : ℤ}
    (hno : hasRunExt u = false) (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (env3104 0) = some z) :
    evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 u = some (.int z) :=
  evalRunVal_3104 0 (Or.inl rfl) hno hnoInit hev

private theorem evalRunVal_3104_b1 {u : SymTerm} {z : ℤ}
    (hno : hasRunExt u = false) (hnoInit : hasInitCellVar u = false)
    (hev : u.eval (env3104 1) = some z) :
    evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 u = some (.int z) :=
  evalRunVal_3104 1 (Or.inr rfl) hno hnoInit hev

private theorem eval_b0_guard_addr_idx :
    HoldsInRV rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 (summary.writes[0]'(by decide)).guard ∧
    evalIntRV rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 (summary.writes[0]'(by decide)).addr = some 16384 ∧
    (summary.writes[0]'(by decide)).elem.indicesAtRV rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 = some [0, 0, 0] := by
  have ht5  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t5  = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht7  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t7  = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht23 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t23 = some (.int 16) := evalRunVal_3104_b0 rfl rfl rfl
  have ht24 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t24 = some (.int 1) := by
    rw [t24]; dsimp only [evalRunVal]; rw [ht5]
    simp only [evalRunVal, ht7, ht23, Bind.bind, Option.bind_some]; rfl
  have ht27 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t27 = some (.int 2) := evalRunVal_3104_b0 rfl rfl rfl
  have ht28 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t28 = some (.int 1) := by
    rw [t28]; dsimp only [evalRunVal]; rw [ht24]
    simp only [evalRunVal, ht27, Bind.bind, Option.bind_some]; rfl
  have ht29 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t29 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht30 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t30 = some (.int 1) := by
    rw [t30]; dsimp only [evalRunVal]; rw [ht28]
    simp only [evalRunVal, ht29, Bind.bind, Option.bind_some]; rfl
  have ht33 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t33 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht36 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t36 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht2  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t2  = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht37 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t37 = some (.int 1) := by
    rw [t37]; dsimp only [evalRunVal]; rw [ht2]; rfl
  have hp88 : withRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) (Var.param 88 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMem3104 88).trans rfl)
  have ht38 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t38 = some (.int 1) := by
    rw [t38]; simp only [evalRunVal, hp88, ht37, Bind.bind, Option.bind_some]; rfl
  have ht39 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t39 = some (.int 1) := by
    rw [t39]; dsimp only [evalRunVal]; rw [ht30]
    simp only [evalRunVal, ht33, ht36, ht38, Bind.bind, Option.bind_some]; rfl
  have ht41 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t41 = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht42 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t42 = some (.int 1) := by
    rw [t42]; dsimp only [evalRunVal]; rw [ht39, ht41]; rfl
  have ht44 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t44 = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht45 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t45 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht48 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t48 = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht49 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t49 = some (.int 1) := by
    rw [t49]; dsimp only [evalRunVal]
    simp only [evalRunVal, ht45, ht48, Bind.bind, Option.bind_some]; rfl
  have ht50 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t50 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht63 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t63 = some (.int 0) := by
    rw [t63]; dsimp only [evalRunVal]; rw [ht44]
    simp only [evalRunVal, ht49, ht50, Bind.bind, Option.bind_some]; rfl
  have ht64 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t64 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht65 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t65 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have hp152 : withRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) (Var.param 152 Width.w64) = some (.int 16384) :=
    load_of_rd_some ((rd_paramMem3104 152).trans rfl)
  have hp160 : withRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) (Var.param 160 Width.w64) = some (.int 2) :=
    load_of_rd_some ((rd_paramMem3104 160).trans rfl)
  have ht68 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t68 = some (.int 16384) := by
    rw [t68]; simp only [evalRunVal, hp152, hp160, ht63, ht64, ht44, ht49, ht65, Bind.bind, Option.bind_some]; rfl
  have ht69 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t69 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht8  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t8  = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht10 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t10 = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht70 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t70 = some (.int 0) := by
    rw [t70]; dsimp only [evalRunVal]; rw [ht8]; rfl
  have ht81 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t81 = some (.int 0) := by
    rw [t81]; dsimp only [evalRunVal]; rw [ht8]; rfl
  have ht88 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t88 = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht89 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t89 = some (.int 1) := by
    rw [t89]; dsimp only [evalRunVal]; rw [ht88, ht10]; rfl
  have ht74 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t74 = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht91 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t91 = some (.int 1) := evalRunVal_3104_b0 rfl rfl rfl
  have ht92 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t92 = some (.int 1) := by
    rw [t92]; dsimp only [evalRunVal]; rw [ht74]
    simp only [evalRunVal, ht91, Bind.bind, Option.bind_some]; rfl
  have ht93 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t93 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht101 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t101 = some (.int 0) := evalRunVal_3104_b0 rfl rfl rfl
  have ht98 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t98 = some (.int 0) := by
    rw [t98]; dsimp only [evalRunVal]; rw [ht70]; dsimp only [Bind.bind, Option.bind]
    rw [ht81]; dsimp only [Bind.bind, Option.bind]
    rw [ht89]; dsimp only [Bind.bind, Option.bind]
    rw [ht92]; dsimp only [Bind.bind, Option.bind]
    rw [ht93]; rfl
  have ht103 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104 t103 = some (.int 0) := by
    rw [t103]; dsimp only [evalRunVal]; rw [ht70]; dsimp only [Bind.bind, Option.bind]
    rw [ht81]; dsimp only [Bind.bind, Option.bind]
    rw [ht89]; dsimp only [Bind.bind, Option.bind]
    rw [ht92]; dsimp only [Bind.bind, Option.bind]
    rw [ht101]; rfl
  refine ⟨ht42, by simp [summary, evalIntRV, ht68], ?_⟩
  change [t69, t98, t103].mapM (evalIntRV rv3104 (threadEnv L3104 ⟨0, 0, 0⟩ 0) M3104) = some [0, 0, 0]
  simp [evalIntRV, ht69, ht98, ht103]

private theorem eval_b1_guard_addr_idx :
    HoldsInRV rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 (summary.writes[0]'(by decide)).guard ∧
    evalIntRV rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 (summary.writes[0]'(by decide)).addr = some 16384 ∧
    (summary.writes[0]'(by decide)).elem.indicesAtRV rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 = some [1, 0, 0] := by
  have ht5  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t5  = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht7  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t7  = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht23 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t23 = some (.int 16) := evalRunVal_3104_b1 rfl rfl rfl
  have ht24 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t24 = some (.int 1) := by
    rw [t24]; dsimp only [evalRunVal]; rw [ht5]
    simp only [evalRunVal, ht7, ht23, Bind.bind, Option.bind_some]; rfl
  have ht27 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t27 = some (.int 2) := evalRunVal_3104_b1 rfl rfl rfl
  have ht28 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t28 = some (.int 1) := by
    rw [t28]; dsimp only [evalRunVal]; rw [ht24]
    simp only [evalRunVal, ht27, Bind.bind, Option.bind_some]; rfl
  have ht29 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t29 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht30 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t30 = some (.int 1) := by
    rw [t30]; dsimp only [evalRunVal]; rw [ht28]
    simp only [evalRunVal, ht29, Bind.bind, Option.bind_some]; rfl
  have ht33 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t33 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht36 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t36 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht2  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t2  = some (.int 140737488355328) := evalRunVal_3104_b1 rfl rfl rfl
  have ht37 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t37 = some (.int 1) := by
    rw [t37]; dsimp only [evalRunVal]; rw [ht2]; rfl
  have hp88 : withRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) (Var.param 88 Width.w32) = some (.int 1) :=
    load_of_rd_some ((rd_paramMem3104 88).trans rfl)
  have ht38 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t38 = some (.int 1) := by
    rw [t38]; simp only [evalRunVal, hp88, ht37, Bind.bind, Option.bind_some]; rfl
  have ht39 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t39 = some (.int 1) := by
    rw [t39]; dsimp only [evalRunVal]; rw [ht30]
    simp only [evalRunVal, ht33, ht36, ht38, Bind.bind, Option.bind_some]; rfl
  have ht41 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t41 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht42 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t42 = some (.int 1) := by
    rw [t42]; dsimp only [evalRunVal]; rw [ht39, ht41]; rfl
  have ht44 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t44 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht45 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t45 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht48 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t48 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht49 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t49 = some (.int 1) := by
    rw [t49]; dsimp only [evalRunVal]
    simp only [evalRunVal, ht45, ht48, Bind.bind, Option.bind_some]; rfl
  have ht50 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t50 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht63 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t63 = some (.int 0) := by
    rw [t63]; dsimp only [evalRunVal]; rw [ht44]
    simp only [evalRunVal, ht49, ht50, Bind.bind, Option.bind_some]; rfl
  have ht64 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t64 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht65 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t65 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have hp152 : withRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) (Var.param 152 Width.w64) = some (.int 16384) :=
    load_of_rd_some ((rd_paramMem3104 152).trans rfl)
  have hp160 : withRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) (Var.param 160 Width.w64) = some (.int 2) :=
    load_of_rd_some ((rd_paramMem3104 160).trans rfl)
  have ht68 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t68 = some (.int 16384) := by
    rw [t68]; simp only [evalRunVal, hp152, hp160, ht63, ht64, ht44, ht49, ht65, Bind.bind, Option.bind_some]; rfl
  have ht69 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t69 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht8  : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t8  = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht10 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t10 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht70 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t70 = some (.int 0) := by
    rw [t70]; dsimp only [evalRunVal]; rw [ht8]; rfl
  have ht81 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t81 = some (.int 0) := by
    rw [t81]; dsimp only [evalRunVal]; rw [ht8]; rfl
  have ht88 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t88 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht89 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t89 = some (.int 1) := by
    rw [t89]; dsimp only [evalRunVal]; rw [ht88, ht10]; rfl
  have ht74 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t74 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht91 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t91 = some (.int 1) := evalRunVal_3104_b1 rfl rfl rfl
  have ht92 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t92 = some (.int 1) := by
    rw [t92]; dsimp only [evalRunVal]; rw [ht74]
    simp only [evalRunVal, ht91, Bind.bind, Option.bind_some]; rfl
  have ht93 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t93 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht101 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t101 = some (.int 0) := evalRunVal_3104_b1 rfl rfl rfl
  have ht98 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t98 = some (.int 0) := by
    rw [t98]; dsimp only [evalRunVal]; rw [ht70]; dsimp only [Bind.bind, Option.bind]
    rw [ht81]; dsimp only [Bind.bind, Option.bind]
    rw [ht89]; dsimp only [Bind.bind, Option.bind]
    rw [ht92]; dsimp only [Bind.bind, Option.bind]
    rw [ht93]; rfl
  have ht103 : evalRunVal rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104 t103 = some (.int 0) := by
    rw [t103]; dsimp only [evalRunVal]; rw [ht70]; dsimp only [Bind.bind, Option.bind]
    rw [ht81]; dsimp only [Bind.bind, Option.bind]
    rw [ht89]; dsimp only [Bind.bind, Option.bind]
    rw [ht92]; dsimp only [Bind.bind, Option.bind]
    rw [ht101]; rfl
  refine ⟨ht42, by simp [summary, evalIntRV, ht68], ?_⟩
  change [t69, t98, t103].mapM (evalIntRV rv3104 (threadEnv L3104 ⟨0, 0, 1⟩ 0) M3104) = some [1, 0, 0]
  simp [evalIntRV, ht69, ht98, ht103]

/-- Formal disproof of `OneWriterWithRV` on `FlashAttnFwdCombine` (`Varlen = true`, `6f43da42e4`)
for `FA3/#3104`: with `cu_seqlens = 0` and `seqused = [1, 1]` (`B = 2`), both CTA `⟨0, 0, 0⟩`
(`b = 0`) and CTA `⟨0, 0, 1⟩` (`b = 1`) write `W[0]` (`site 576`, `softmax_lse`) to the identical
address `ptr_LSE + 0 = 16384` for distinct in-shape elements `[0, 0, 0]` and `[1, 0, 0]`. -/
theorem not_one_writer_issue3104 :
    summary.LaunchFits (memSpec (𝕜 := ℝ)).block L3104 ∧
    ¬ summary.OneWriterWithRV (memSpec (𝕜 := ℝ)) L3104 M3104 sz3104 s3104 i3104 rv3104
        (summary.writes[0]'(by decide)) := by
  refine ⟨launchFits_L3104, fun hOW => ?_⟩
  have hw0_mem : summary.writes[0]'(by decide) ∈ summary.writes := List.getElem_mem (by decide)
  have hgrid0 : InGrid L3104 summary.ntid ⟨0, 0, 0⟩ 0 := by
    have hnt : summary.ntid = 256 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hgrid1 : InGrid L3104 summary.ntid ⟨0, 0, 1⟩ 0 := by
    have hnt : summary.ntid = 256 := rfl
    rw [hnt]; exact ⟨by decide, by decide, by decide, by decide⟩
  have hloop : (summary.writes[0]'(by decide)).loop = none := rfl
  obtain ⟨hgd0, had0, hidx0⟩ := eval_b0_guard_addr_idx
  obtain ⟨hgd1, had1, hidx1⟩ := eval_b1_guard_addr_idx
  have hres := hOW (summary.writes[0]'(by decide)) hw0_mem ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ 0 0 0 0 16384 16384
    hgrid0 hgrid1 (by rw [hloop]; trivial) (by rw [hloop]; trivial)
    (by rw [hloop]; exact hgd0) (by rw [hloop]; exact hgd1)
    (by rw [hloop]; exact had0) (by rw [hloop]; exact had1)
    (Or.inl rfl)
  obtain ⟨_, _, hsame | ⟨hpad0, _⟩⟩ := hres
  · obtain ⟨_, _, heq_idx⟩ := hsame
    rw [hloop] at heq_idx
    dsimp only [LoopSummary.envAt] at heq_idx
    rw [hidx0, hidx1] at heq_idx
    cases heq_idx
  · exact hpad0 _ rfl _ rfl [0, 0, 0] (by rw [hloop]; exact hidx0) 0 (by decide) (by
      dsimp (config := { instances := true }) only [MemSpec.of, memSpec, FlashAttnFwdCombine_spec, sz3104,
        Spec.TensorLayout.of, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape, bumpLast]
      exact ⟨by decide, by decide, by decide, trivial⟩)

#print axioms not_one_writer_issue3104

end FA_3.FlashAttnFwdCombine.«6f43da42e4».Disproof
