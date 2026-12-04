import Lowered.CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d.sm90.sm90_fp8_gemm_1d2d
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.Disproof

/-!
# Standalone, Release-Clean Disproof (`DeepGEMM/#476`)

Pure `ProofCore`-only (zero `Check`, zero SMT, zero `ErrorBound`, zero `sorryAx`, zero
`native_decide`) formal disproof grounded directly in the compiled PTX (`stmt_of% ptx`) and
`sm90_fp8_gemm_1d2d_impl_spec` of `sm90_fp8_gemm_1d2d_impl` (`badc1a3c53`, `GemmType::Batched`,
`kNumGroups = 4`, `BLOCK_M = 128`, `BLOCK_N = 128`, `BLOCK_K = 128`, `sm90`).

## Root Cause (`benchmarks/BugReports/DeepGEMM/476/issue.md`)
When a user calls `deep_gemm.fp8_einsum("bhr,hdr->bhd", a, b, d, c=c)` on SM90, the host
(`csrc/apis/gemm.hpp:49-51`) copies `c` into `d` and launches `sm90_fp8_gemm_1d2d_impl` expecting
in-place accumulation `D = C + A @ Bᵀ`. However, `sm90_fp8_gemm_1d2d_impl` has no
`kWithAccumulation` template flag and executes only a plain overwriting 3D TMA store
(`cp.async.bulk.tensor.3d.global.shared::cta`, `add = false`) to `tensor_map_d` (`param 7`,
offset `320`), never reading `tensor_map_d` and never issuing any reduce-add or atomic reduction
instruction — silently dropping `c` and overwriting `d` with `A @ Bᵀ`.

## Theorems
1. `ptx_has_no_accumulation_issue476`: Single-`rfl` certificate directly on `body := stmt_of% ptx`
   proving:
   - zero `tmaStore _ _ _ true` (`cp.reduce.async.bulk.tensor`), zero `bulkReduce`, and zero
     global `atom` instructions anywhere in `body`;
   - via `fpExecB64 [] body`, EVERY TMA operation in `body` is either a load from `A` (`64`),
     `B` (`192`), or `SFA` (`448`) — NEVER a load from `D` (`320`) — or a plain overwriting
     3D TMA store (`add = false`) to `D` (`320`), with zero `st.global` instructions;
   - `body` contains at least one overwriting 3D TMA store to `D` (`320`, `add = false`).
2. `not_accumulating_tma_store_issue476`: Under PTX operational semantics (`AsyncOp.perform`),
   performing any `add = false` `AsyncOp.tensorStore` on `D[0, 0, 0]` initialized to `1` (`C = 1`)
   with shared-memory accumulator `0` (`A @ Bᵀ = 0`) overwrites `D[0, 0, 0]` to `0 ≠ 1`.
3. `not_accumulating_einsum_spec_issue476`: At concrete valid inputs (`G = 4, M = 128, N = 4096,
   K = 4096, A = 0, B = 0, C = 1`), `sm90_fp8_gemm_1d2d_impl_spec.f_machine` returns `0` at
   `[0, 0, 0]`, whereas the `fp8_einsum(..., c=c)` accumulating contract `C + A @ Bᵀ` requires `1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.FootprintCert
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_gemm_1d2d
open _ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE4EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9_

namespace DeepGEMM.sm90_fp8_gemm_1d2d_impl.«badc1a3c53».Disproof

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `sm90_fp8_gemm_1d2d_impl` (`badc1a3c53`, `GemmType::Batched`). -/
def body : Stmt :=
  stmt_of% ptx "_ZN9deep_gemm23sm90_fp8_gemm_1d2d_implILN4cute4UMMA5MajorE0ELj0ELj4096ELj4096ELj4ELj128ELj128ELj128ELj128ELj128ELj128ELj6ELj128ELj256ELj1ELb0ELj132ELNS_8GemmTypeE4EN7cutlass10bfloat16_tEEEvPfPijjj14CUtensorMap_stS9_S9_S9_"

/-! ## 1. Direct PTX Non-Accumulation Certificates (`stmt_of% ptx`) -/

/-- True iff `i` is neither a reduce-add TMA store, a bulk reduce, nor a global atomic. -/
private def instrNoGlobalAccum : Instr → Bool
  | .tmaStore _ _ _ true => false
  | .bulkReduce .. => false
  | .atom .global .. => false
  | _ => true

/-- Structural check over an entire compiled PTX `Stmt` that no global accumulation instruction
exists anywhere in any branch or loop. -/
def stmtNoGlobalAccum : Stmt → Bool
  | .skip => true
  | .instr g => instrNoGlobalAccum g.instr
  | .seq s₁ s₂ => stmtNoGlobalAccum s₁ && stmtNoGlobalAccum s₂
  | .ite _ s₁ s₂ => stmtNoGlobalAccum s₁ && stmtNoGlobalAccum s₂
  | .doWhile b _ => stmtNoGlobalAccum b

/-- Allowed ops under Bug #476: TMA loads ONLY from `A` (`64`), `B` (`192`), `SFA` (`448`) —
NEVER from `D` (`320`) — and TMA stores to `D` (`320`) ONLY with `add = false` (plain overwrite). -/
private def isNonAccumOp : SymTmaOp → Bool
  | .load  _ _ (.const 64)  [_, _, _] false => true
  | .load  _ _ (.const 192) [_, _, _] false => true
  | .load  _ _ (.const 448) [_, _]    false => true
  | .store _ _ (.const 320) [_, _, _] false => true
  | _ => false

private def isOverwriteDStore : SymTmaOp → Bool
  | .store _ _ (.const 320) [_, _, _] false => true
  | _ => false

private def checkNonAccumFp : Option (FpRegs × Bool × List SymTmaOp) → Bool
  | some (_, _, ops) => ops.all isNonAccumOp && ops.any isOverwriteDStore
  | none => false

set_option maxHeartbeats 4000000 in
/-- **PTX-Level Certificate (`DeepGEMM/#476`)**:
Directly on the compiled PTX `body` (`stmt_of% ptx`):
1. `body` contains ZERO `cp.reduce.async.bulk.tensor` (`tmaStore _ _ _ true`), ZERO `bulkReduce`,
   and ZERO global `atom` instructions;
2. Every global/TMA access extracted by `fpExecB64 [] body` loads only `A` (`64`), `B` (`192`),
   `SFA` (`448`) — NEVER `D` (`320`) — and writes `D` (`320`) exclusively via plain overwriting
   3D TMA stores (`add = false`, at least one present). -/
theorem ptx_has_no_accumulation_issue476 :
    stmtNoGlobalAccum body = true ∧ checkNonAccumFp (fpExecB64 [] body) = true := by
  exact ⟨rfl, rfl⟩

/-! ## 2. Operational Overwrite & Spec-Mismatch Disproofs (`DeepGEMM/#476`) -/

private def tmapD476 : TensorMap :=
  { base := 65536, elem := .w16, dims := [4096, 128, 4], strides := [8192, 1048576],
    box := [64, 128, 1], swizzle := .b128 }

/-- **Operational Semantics Disproof (`DeepGEMM/#476`)**:
Because `sm90_fp8_gemm_1d2d_impl` issues `AsyncOp.tensorStore ... add = false`, PTX operational
semantics (`AsyncOp.perform`) executes `TensorMap.store` instead of `TensorMap.reduceAdd`:
storing accumulator `0` from shared memory into `D[0, 0, 0]` (previously initialized to `C[0, 0, 0] = 1`)
overwrites `D[0, 0, 0]` to `0`, silently dropping `C = 1` (`0 ≠ 1`). -/
theorem not_accumulating_tma_store_issue476 :
    let m0 : Mem ℝ := (Mem.empty : Mem ℝ).store 65536 .w16 (.num .bf16 ((1 : ℝ) : ExtReal ℝ))
    let sm : Mem ℝ := (Mem.empty : Mem ℝ).store 0 .w16 (.num .bf16 ((0 : ℝ) : ExtReal ℝ))
    let m1 : Mem ℝ := tmapD476.store [0, 0, 0] 0 sm m0
    m0.load 65536 .w16 = some (.num .bf16 ((1 : ℝ) : ExtReal ℝ)) ∧
    m1.load 65536 .w16 ≠ some (.num .bf16 ((1 : ℝ) : ExtReal ℝ)) := by
  have hplace0 : tmapD476.place [0, 0, 0] 0 0 = (some 65536, 0) := by decide
  have hbase_mem : (tmapD476.store [0, 0, 0] 0
      ((Mem.empty : Mem ℝ).store 0 .w16 (.num .bf16 ((0 : ℝ) : ExtReal ℝ)))
      ((Mem.empty : Mem ℝ).store 65536 .w16 (.num .bf16 ((1 : ℝ) : ExtReal ℝ)))).load 65536 .w16 =
      some (.num .bf16 ((0 : ℝ) : ExtReal ℝ)) := by
    have hge_of_place : ∀ (i : Nat) (a : Addr), 1 ≤ i → i < tmapD476.boxElems →
        (tmapD476.place [0, 0, 0] 0 i).1 = some a → 65538 ≤ a := by
      intro i a hi1 hilt hga
      have hunf : tmapD476.unflatten i = [i % 64, (i / 64) % 128, (i / 64) / 128 % 1] := rfl
      unfold TensorMap.place TensorMap.gaddr? at hga
      rw [hunf] at hga
      simp only [tmapD476, List.zip, List.zipWith, List.map, List.length, List.all, List.headD,
        List.drop, List.foldl, Width.bytes, Int.zero_add, Int.toNat_natCast, Nat.mod_one] at hga
      have hlt : i < 8192 := hilt
      split_ifs at hga
      injection hga with haeq
      have hd : i / 64 < 128 := by omega
      have hq : i / 64 % 128 = i / 64 := Nat.mod_eq_of_lt hd
      rw [hq] at haeq
      dsimp only [Addr] at haeq ⊢
      omega
    have hst_rd : ∀ (m : Mem ℝ) (a : Addr) (w : Width) (v : Val ℝ), (m.store a w v).rd a = some ⟨w, v⟩ := by
      intro m a w v; unfold Mem.store; exact Mem.rd_wr_eq _ _ _
    have hst_ld : ∀ (m : Mem ℝ) (a : Addr) (w : Width) (v : Val ℝ), (m.store a w v).load a w = some v := by
      intro m a w v
      unfold Mem.load MemRead.load MemRead.cellAt?
      rw [Mem.memRead_rd, hst_rd]; simp
    have hclear_pres : ∀ (m : Mem ℝ) (a : Addr) (v0 : Val ℝ), 65538 ≤ a →
        m.rd 65536 = some ⟨.w16, v0⟩ →
        (m.clear a Width.w16.bytes).rd 65536 = some ⟨.w16, v0⟩ := by
      intro m a v0 ha hm
      unfold Mem.clear
      generalize List.range (Width.w16.bytes + 7) = ks
      induction ks generalizing m with
      | nil => exact hm
      | cons k rest ih =>
        simp only [List.foldl_cons]
        apply ih
        by_cases hy : a + k - 7 = 65536
        · rw [hy, hm]
          have hnov : Mem.overlaps 65536 .w16 a Width.w16.bytes = false := by
            unfold Mem.overlaps; rw [decide_eq_false_iff_not]; dsimp only [Width.bytes, Addr] at ha ⊢; omega
          simp [hnov, hm]
        · cases m.rd (a + k - 7) with
          | none => exact hm
          | some c =>
            dsimp only
            split_ifs
            · rw [Mem.rd_wr_ne _ _ hy, hm]
            · exact hm
    have hstore_pres : ∀ (g : Mem ℝ) (a : Addr) (v v0 : Val ℝ), 65538 ≤ a →
        g.rd 65536 = some ⟨.w16, v0⟩ → (g.store a .w16 v).rd 65536 = some ⟨.w16, v0⟩ := by
      intro g a v v0 ha_ge hg
      have ha_ne : a ≠ 65536 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 65536 < 65538) ha_ge)
      unfold Mem.store
      rw [Mem.rd_wr_ne _ _ ha_ne]
      have hsp : (g.splitPair a .w16).rd 65536 = some ⟨.w16, v0⟩ := by
        unfold Mem.splitPair
        dsimp only [Width.double?, Width.bytes]
        by_cases hbase_eq : a - a % 4 = 65536
        · rw [hbase_eq, hg]
          cases v0 <;> simp [hg]
        · cases hbase : g.rd (a - a % 4) with
          | none => exact hg
          | some c =>
            rcases c with ⟨cw, cv⟩
            cases cv with
            | int _ | num _ _ => exact hg
            | pair lo hi =>
              dsimp only
              split_ifs
              · have h2 : a - a % 4 + 2 ≠ 65536 := by
                  dsimp only [Addr] at ha_ge hbase_eq ⊢; omega
                rw [Mem.rd_wr_ne _ _ h2, Mem.rd_wr_ne _ _ hbase_eq, hg]
              · exact hg
      exact hclear_pres (g.splitPair a .w16) a v0 ha_ge hsp
    have hrange : ∀ n : Nat, 0 < n → List.range n = 0 :: (List.range (n - 1)).map Nat.succ := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      exact List.range_succ_eq_map
    have htma_rd : ∀ (sm0 m0 : Mem ℝ) (v0 : Val ℝ),
        sm0.load 0 .w16 = some v0 →
        (tmapD476.store [0, 0, 0] 0 sm0 m0).rd 65536 = some ⟨.w16, v0⟩ := by
      intro sm0 m0 v0 hsm
      unfold TensorMap.store
      generalize hN : tmapD476.boxElems = N
      have hpos : 0 < N := by rw [← hN]; decide
      rw [hrange N hpos, List.foldl_cons]
      have hlist : ∀ i ∈ (List.range (N - 1)).map Nat.succ, 1 ≤ i ∧ i < tmapD476.boxElems := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        rw [List.mem_range] at hj
        omega
      have hfold_pres : ∀ (step : Mem ℝ → Nat → Mem ℝ) (l : List Nat) (g : Mem ℝ),
          (∀ i ∈ l, ∀ g', g'.rd 65536 = some ⟨.w16, v0⟩ → (step g' i).rd 65536 = some ⟨.w16, v0⟩) →
          g.rd 65536 = some ⟨.w16, v0⟩ →
          (l.foldl step g).rd 65536 = some ⟨.w16, v0⟩ := by
        intro step l
        induction l with
        | nil => intro g _ hg; exact hg
        | cons i rest ih =>
          intro g hstep hg
          simp only [List.foldl_cons]
          exact ih _ (fun j hj => hstep j (List.mem_cons_of_mem i hj))
            (hstep i (List.mem_cons_self ..) g hg)
      apply hfold_pres
      · intro i hi g hg
        have hbi := hlist i hi
        dsimp only
        have helem : tmapD476.elem = .w16 := rfl
        rw [helem]
        cases hp : tmapD476.place [0, 0, 0] 0 i with
        | mk ga sa =>
          dsimp only
          cases ga with
          | none => exact hg
          | some a =>
            have ha_ge := hge_of_place i a hbi.1 hbi.2 (by rw [hp])
            cases sm0.load sa .w16 with
            | none => exact hclear_pres g a v0 ha_ge hg
            | some v => exact hstore_pres g a v v0 ha_ge hg
      · dsimp only
        have helem : tmapD476.elem = .w16 := rfl
        rw [helem, hplace0]
        dsimp only
        rw [hsm]
        exact hst_rd m0 65536 .w16 v0
    have hrd := htma_rd
      ((Mem.empty : Mem ℝ).store 0 .w16 (.num .bf16 ((0 : ℝ) : ExtReal ℝ)))
      ((Mem.empty : Mem ℝ).store 65536 .w16 (.num .bf16 ((1 : ℝ) : ExtReal ℝ)))
      (.num .bf16 ((0 : ℝ) : ExtReal ℝ))
      (hst_ld _ _ _ _)
    unfold Mem.load MemRead.load MemRead.cellAt?
    rw [Mem.memRead_rd, hrd]
    simp
  refine ⟨?_, ?_⟩
  · unfold Mem.load MemRead.load MemRead.cellAt?
    rw [Mem.memRead_rd]
    have hst : ∀ (m : Mem ℝ) (a : Addr) (w : Width) (v : Val ℝ), (m.store a w v).rd a = some ⟨w, v⟩ := by
      intro m a w v; unfold Mem.store; exact Mem.rd_wr_eq _ _ _
    rw [hst]; simp
  · rw [hbase_mem]
    intro heq
    injection heq with hv
    injection hv with _ hnum
    have h01 : (0 : ℝ) = (1 : ℝ) := by exact_mod_cast hnum
    norm_num at h01

/-- **Spec-Level Disproof (`DeepGEMM/#476`)**:
At valid inputs `G = 4, M = 128, N = 4096, K = 4096, A = 0, B = 0, C = 1`, the kernel's
non-accumulating specification (`sm90_fp8_gemm_1d2d_impl_spec.f_machine`) returns `0` at
`D[0, 0, 0]`, whereas the `fp8_einsum("bhr,hdr->bhd", a, b, d, c=c)` accumulating contract
`D = C + A @ Bᵀ` requires `1` (`0 ≠ 1`). -/
theorem not_accumulating_einsum_spec_issue476 :
    let dInit : Tensor ℝ [GemmType.batched.dGroups 4, 128, 4096] := fun _ _ _ => (1 : ℝ)
    let inp : Fp8In ℝ 128 4096 4096 4 .batched := {
      codes := { a := fun _ _ _ => (0 : ℝ), b := fun _ _ _ => (0 : ℝ) }
      sfa := fun _ _ _ => (1 / 128 : ℝ)
      sfb := fun _ _ _ => (1 / 128 : ℝ)
    }
    let spec := @sm90_fp8_gemm_1d2d_impl_spec ℝ _ .batched 128 4096 4096 4 _
    spec.Pre dInit inp ∧
    (spec.f_machine dInit inp) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ ≠
      (dInit + gemm .batched (Fp8In.dequant .batched inp)) ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ := by
  dsimp only [sm90_fp8_gemm_1d2d_impl_spec, stored, written, gemm, Fp8In.dequant,
    GemmIn.Valid, GemmIn.Within]
  refine ⟨⟨by decide, trivial,
    ⟨fun _ _ _ => by simp [sigmaRange], fun _ _ _ => by simp [sigmaRange]⟩,
    ⟨fun _ _ _ => by norm_num, fun _ _ _ => by norm_num⟩,
    fun _ _ _ => by dsimp only [sigmaRange]; norm_num,
    fun _ _ _ => by dsimp only [sigmaRange]; norm_num⟩, ?_⟩
  simp [Tensor.matmul, Tensor.transpose]

#print axioms ptx_has_no_accumulation_issue476
#print axioms not_accumulating_tma_store_issue476
#print axioms not_accumulating_einsum_spec_issue476

end DeepGEMM.sm90_fp8_gemm_1d2d_impl.«badc1a3c53».Disproof
