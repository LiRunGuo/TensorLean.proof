import FA3.FlashAttnFwdCombine.Common

/-! Shared `ProofCore`-only Varlen configuration, precondition extraction, and spec view evaluators
for all 27 `Varlen=1` `FA-3/FlashAttnFwdCombine` instances (`kBlockM ∈ {16, 8}`, `logS ∈ {4..8}`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open FA_3.FlashAttnFwdCombine.Common
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)

namespace FA_3.FlashAttnFwdCombine.VarlenBase

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem string_append_ne_of_idx_ne {s pref rest : String} {i : ℕ}
    (hi : i < pref.toByteArray.data.size)
    (hne : s.toByteArray.data[i]? ≠ pref.toByteArray.data[i]?) :
    s ≠ pref ++ rest := by
  intro heq
  apply hne
  have hba : s.toByteArray.data = (pref ++ rest).toByteArray.data :=
    congrArg (fun x => x.toByteArray.data) heq
  rw [hba, String.toByteArray_append, ByteArray.data_append, Array.getElem?_append_left hi]

theorem list_lookup_append_none_at {α : Type} (pref rest : String) (xs : List (String × α)) (i j : ℕ)
    (hi : i < pref.toByteArray.data.size) (hj : j < pref.toByteArray.data.size)
    (h : xs.all (fun p => (p.1.toByteArray.data[i]? != pref.toByteArray.data[i]?) ||
      (p.1.toByteArray.data[j]? != pref.toByteArray.data[j]?)) = true) :
    (List.lookup (pref ++ rest) xs).isSome = false := by
  apply list_lookup_none_of_all_ne
  intro p hp
  have hb := List.all_eq_true.mp h p hp
  rcases Bool.or_eq_true_iff.mp hb with h1 | h2
  · exact (string_append_ne_of_idx_ne hi (by simpa using h1)).symm
  · exact (string_append_ne_of_idx_ne hj (by simpa using h2)).symm

structure VarlenCfg (params : List Param) (binding : Binding) where
  pName      : String
  kBlockM    : ℕ
  kBlockK    : ℕ
  kMaxSplits : ℕ
  oFmt       : FloatFormat
  hkBlockM   : 0 < kBlockM
  hkBlockK   : 0 < kBlockK
  hparams    : params = [⟨pName, 0, 296⟩]
  hVarlen    : binding "Varlen" = some (.compileTime 1)
  hBM        : binding "kBlockM" = some (.compileTime kBlockM)
  hBK        : binding "kBlockK" = some (.compileTime kBlockK)
  hMaxSplits : binding "kMaxSplits" = some (.compileTime kMaxSplits)
  hElemsLoad : binding "kGmemElemsPerLoad" = some (.compileTime 4)
  hMaxThr    : binding "MaxThreadsPerBlock" = some (.compileTime 256)
  hGridX     : binding "gridDim.x" = some (.sreg .nctaidX)
  hGridY     : binding "gridDim.y" = some (.sreg .nctaidY)
  hGridZ     : binding "gridDim.z" = some (.sreg .nctaidZ)
  hBlkX      : binding "blockDim.x" = some (.sreg .ntidX)
  hBlkY      : binding "blockDim.y" = some (.sreg .ntidY)
  hBlkZ      : binding "blockDim.z" = some (.sreg .ntidZ)
  hp_b       : binding "params.b" = some (.param pName 0 (.int .w32 true))
  hp_ptrOP   : binding "params.ptr_O_partial" = some (.param pName 8 (.pointer (.float .fp32)))
  hp_sOP1    : binding "params.shape_O_partial[1]" = some (.param pName 20 (.int .w32 true))
  hp_stOP0   : binding "params.stride_O_partial[0]" = some (.param pName 40 (.int .w64 true))
  hp_stOP1   : binding "params.stride_O_partial[1]" = some (.compileTime 1)
  hp_stOP2   : binding "params.stride_O_partial[2]" = some (.param pName 48 (.int .w64 true))
  hp_stOP3   : binding "params.stride_O_partial[3]" = some (.param pName 56 (.int .w64 true))
  hp_stOP4   : binding "params.stride_O_partial[4]" = some (.param pName 64 (.int .w64 true))
  hp_ptrLP   : binding "params.ptr_LSE_partial" = some (.param pName 72 (.pointer (.float .fp32)))
  hp_sLP0    : binding "params.shape_LSE_partial[0]" = some (.param pName 80 (.int .w32 true))
  hp_sLP1    : binding "params.shape_LSE_partial[1]" = some (.param pName 84 (.int .w32 true))
  hp_sLP2    : binding "params.shape_LSE_partial[2]" = some (.param pName 88 (.int .w32 true))
  hp_stLP0   : binding "params.stride_LSE_partial[0]" = some (.compileTime 1)
  hp_stLP1   : binding "params.stride_LSE_partial[1]" = some (.param pName 96 (.int .w64 true))
  hp_stLP2   : binding "params.stride_LSE_partial[2]" = some (.param pName 104 (.int .w64 true))
  hp_stLP3   : binding "params.stride_LSE_partial[3]" = some (.param pName 112 (.int .w64 true))
  hp_ptrO    : binding "params.ptr_O" = some (.param pName 120 (.pointer (.float oFmt)))
  hp_stO0    : binding "params.stride_O[0]" = some (.param pName 128 (.int .w64 true))
  hp_stO1    : binding "params.stride_O[1]" = some (.compileTime 1)
  hp_stO2    : binding "params.stride_O[2]" = some (.param pName 136 (.int .w64 true))
  hp_stO3    : binding "params.stride_O[3]" = some (.param pName 144 (.int .w64 true))
  hp_ptrLSE  : binding "params.ptr_LSE" = some (.param pName 152 (.pointer (.float .fp32)))
  hp_stLSE0  : binding "params.stride_LSE[0]" = some (.compileTime 1)
  hp_stLSE1  : binding "params.stride_LSE[1]" = some (.param pName 160 (.int .w64 true))
  hp_stLSE2  : binding "params.stride_LSE[2]" = some (.param pName 168 (.int .w64 true))
  hp_cu      : binding "params.cu_seqlens" = some (.param pName 200 (.pointer (.int .w32 true)))
  hp_seqused : binding "params.seqused" = some (.param pName 208 (.pointer (.int .w32 true)))
  hp_nsPtr   : binding "params.num_splits_dynamic_ptr" = some (.param pName 216 (.pointer (.int .w32 true)))
  hp_vbPtr   : binding "params.varlen_batch_idx_ptr" = some (.param pName 224 (.pointer (.int .w32 true)))
  hp_sched_b     : binding "scheduler_params.b" = some (.param pName 240 (.int .w32 true))
  hp_sched_nh    : binding "scheduler_params.num_heads" = some (.param pName 244 (.int .w32 true))
  hp_sched_nhkv  : binding "scheduler_params.num_heads_kv" = some (.param pName 248 (.int .w32 true))
  hp_sched_pgqa  : binding "scheduler_params.pack_gqa" = some (.param pName 252 (.bool))
  hp_sched_cu    : binding "scheduler_params.cu_seqlens_q" = some (.param pName 256 (.pointer (.int .w32 true)))
  hp_sched_su    : binding "scheduler_params.seqused_q" = some (.param pName 264 (.pointer (.int .w32 true)))
  hp_sched_prep  : binding "scheduler_params.prepare_seqlen_q_ptr" = some (.param pName 272 (.pointer (.int .w32 true)))
  hp_sched_vb    : binding "scheduler_params.varlen_batch_idx_ptr" = some (.param pName 280 (.pointer (.int .w32 true)))
  hp_sched_algo  : binding "scheduler_params.algo" = some (.param pName 288 (.int .w32 false))
  hp_cu_none : ∀ e : Layout.Expr,
    (binding ((Layout.Expr.var "params.cu_seqlens").get e).toString).isSome = false
  hp_seqused_none : ∀ e : Layout.Expr,
    (binding ((Layout.Expr.var "params.seqused").get e).toString).isSome = false
  hp_nsPtr_none : ∀ e : Layout.Expr,
    (binding ((Layout.Expr.var "params.num_splits_dynamic_ptr").get e).toString).isSome = false
  hp_vbPtr_none : ∀ e : Layout.Expr,
    (binding ((Layout.Expr.var "params.varlen_batch_idx_ptr").get e).toString).isSome = false

def cuStartOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : ℕ) : ℤ :=
  (MemRead.intAt? M₀ (paramInt L 200 .w64 + bMemOf L M₀ b * 4).toNat .w32).getD 0

def cuEndOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : ℕ) : ℤ :=
  (MemRead.intAt? M₀ (paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4).toNat .w32).getD 0

abbrev vlCtaKey (cid : Dim3) : ℤ :=
  ((cid.z : ℤ) * 140737488355328 + (cid.y : ℤ) * 2147483648 + (cid.x : ℤ)) % 2 ^ 64

def ctaBidb (L : Launch 𝕜) (rv : RunVal 𝕜) (cid : Dim3) : ℤ :=
  if paramInt L 288 .w32 = 0 then (cid.z : ℤ) else rv.cuts 141 (vlCtaKey cid) 0

def ctaMBlock (L : Launch 𝕜) (rv : RunVal 𝕜) (cid : Dim3) : ℤ :=
  if paramInt L 288 .w32 = 0 then (cid.x : ℤ) else rv.cuts 143 (vlCtaKey cid) 0

/-- Faithful runtime contract for `FlashAttnFwdCombine`'s `Varlen=1` `algo = 1`
(`LINEARIZE_M_AND_BATCH`) scheduler:
1. Shared-memory broadcast at site `148` (`smem[0] = m_block` from cut `143`,
   `smem[2] = bidb` from cut `141`).
2. Bijective cover between CTA `x` and `(bidb, m_block)` via `rv.cover [141, 143]`.
3. Loop-54 post-loop invariant on the final warp trip `k - 1` (`ctaTrips 54 = k ≥ 1`,
   `32 * (k - 1) < B`, `0 ≤ prevTot ≤ cid.x`, monotone nondecreasing warp prefix sums
   `cuts 121` with `prevTot + cuts 121 < 2^31`). -/
def SafeVarlenAlgo1 (kBlockM : ℕ) (L : Launch 𝕜) (B H : ℕ) (seqlen_q : Fin B → ℕ)
    (rv : RunVal 𝕜) : Prop :=
  paramInt L 288 .w32 = 1 →
    (∀ cid : Dim3, cid.x < L.nctaid.x → cid.y < L.nctaid.y → cid.z < L.nctaid.z →
      rv.sharedLoad 148 0 .w32 cid.x cid.y cid.z = some (.int (rv.cuts 143 (vlCtaKey cid) 0)) ∧
      rv.sharedLoad 148 2 .w32 cid.x cid.y cid.z = some (.int (rv.cuts 141 (vlCtaKey cid) 0))) ∧
    (∀ (b : Fin B) (mb : ℕ), (mb : ℤ) * (kBlockM : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) →
      ∃ cx : ℕ, cx < L.nctaid.x ∧
        rv.cover [141, 143] [(b : ℤ), (mb : ℤ)] = some (cx : ℤ) ∧
        ∀ cy : ℕ, cy < L.nctaid.y →
          rv.cuts 141 (vlCtaKey ⟨cx, cy, 0⟩) 0 = (b : ℤ) ∧
          rv.cuts 143 (vlCtaKey ⟨cx, cy, 0⟩) 0 = (mb : ℤ)) ∧
    (∀ cid1 cid2 : Dim3,
      cid1.x < L.nctaid.x → cid2.x < L.nctaid.x →
      cid1.y < L.nctaid.y → cid1.y = cid2.y → cid1.z = 0 → cid2.z = 0 →
      rv.cuts 141 (vlCtaKey cid1) 0 < (B : ℤ) →
      rv.cuts 141 (vlCtaKey cid1) 0 = rv.cuts 141 (vlCtaKey cid2) 0 →
      rv.cuts 143 (vlCtaKey cid1) 0 = rv.cuts 143 (vlCtaKey cid2) 0 →
      cid1.x = cid2.x) ∧
    (∀ cid : Dim3, cid.x < L.nctaid.x → cid.y < L.nctaid.y → cid.z < L.nctaid.z →
      ∃ k : ℕ, rv.ctaTrips 54 cid.x = some (k : ℤ) ∧
        1 ≤ k ∧ 32 * ((k : ℤ) - 1) < (B : ℤ) ∧
        let prevTot := rv.cuts 54 (vlCtaKey cid) (0 + 18446744073709551616 * ((k : ℤ) - 1))
        0 ≤ prevTot ∧ prevTot ≤ (cid.x : ℤ) ∧
        (∀ i : ℕ, i < 32 →
          0 ≤ rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) ∧
          prevTot + rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) < 2 ^ 31) ∧
        (∀ i j : ℕ, i ≤ j → j < 32 →
          rv.cuts 121 (vlCtaKey cid) ((i : ℤ) + 18446744073709551616 * ((k : ℤ) - 1)) ≤
          rv.cuts 121 (vlCtaKey cid) ((j : ℤ) + 18446744073709551616 * ((k : ℤ) - 1))))

def SafeVarlenRV (kBlockM : ℕ) (params : List Param) (binding : Binding)
    (L : Launch 𝕜) (M₀ : Mem 𝕜) (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ)
    (rv : RunVal 𝕜) : Prop :=
  SafeVarlenAlgo1 kBlockM L B H seqlen_q rv ∧
  ((∀ b : Fin B, 1 < numSplits b ∧ (H : ℤ) * (seqlen_q b : ℤ) + (kBlockM - 1 : ℕ) < 2 ^ 31) ∧ 0 < Dv) ∧
  (∀ b : Fin B, (seqlen_q b * H) % kBlockM = 0) ∧
  ViewsInMemory (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits) params binding L M₀ ∧
  (rv.spec "sz.B" [] = some (.int B) ∧
   rv.spec "sz.H" [] = some (.int H) ∧
   ∀ b : Fin B, rv.spec "sz.seqlen_q" [(b : ℤ)] = some (.int (seqlen_q b)))

structure PreFactsVL (kBlockM kBlockK kMaxSplits : ℕ) (L : Launch 𝕜) (M₀ : Mem 𝕜)
    (B H Dv : ℕ) (seqlen_q numSplits : Fin B → ℕ) : Prop where
  hntid     : L.ntid = some ⟨256, 1, 1⟩
  hgy       : (L.nctaid.y : ℤ) = ((Dv : ℤ) + (kBlockK - 1 : ℕ)) / kBlockK
  halgo_01  : paramInt L 288 .w32 = 0 ∨ paramInt L 288 .w32 = 1
  hgz_algo0 : paramInt L 288 .w32 = 0 → L.nctaid.z = B
  hgz_algo1 : paramInt L 288 .w32 = 1 → L.nctaid.z = 1
  hgx_algo0 : paramInt L 288 .w32 = 0 → ∀ b : Fin B, (seqlen_q b : ℤ) * (H : ℤ) ≤ (L.nctaid.x : ℤ) * kBlockM
  hload_0   : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_8   : MemRead.load L.param 8 .w64 = some (.int (paramInt L 8 .w64))
  hload_20  : MemRead.load L.param 20 .w32 = some (.int (paramInt L 20 .w32))
  hload_40  : MemRead.load L.param 40 .w64 = some (.int (paramInt L 40 .w64))
  hload_48  : MemRead.load L.param 48 .w64 = some (.int (paramInt L 48 .w64))
  hload_56  : MemRead.load L.param 56 .w64 = some (.int (paramInt L 56 .w64))
  hload_72  : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hload_80  : MemRead.load L.param 80 .w32 = some (.int (paramInt L 80 .w32))
  hload_84  : MemRead.load L.param 84 .w32 = some (.int (paramInt L 84 .w32))
  hload_88  : MemRead.load L.param 88 .w32 = some (.int (paramInt L 88 .w32))
  hload_96  : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hload_104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hload_120 : MemRead.load L.param 120 .w64 = some (.int (paramInt L 120 .w64))
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hload_152 : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hload_160 : MemRead.load L.param 160 .w64 = some (.int (paramInt L 160 .w64))
  hload_200 : MemRead.load L.param 200 .w64 = some (.int (paramInt L 200 .w64))
  hload_208 : MemRead.load L.param 208 .w64 = some (.int (paramInt L 208 .w64))
  hload_216 : MemRead.load L.param 216 .w64 = some (.int (paramInt L 216 .w64))
  hload_224 : MemRead.load L.param 224 .w64 = some (.int (paramInt L 224 .w64))
  hload_288 : MemRead.load L.param 288 .w32 = some (.int (paramInt L 288 .w32))
  hint_0    : MemRead.intAt? L.param 0 .w32 = some (paramInt L 0 .w32)
  hint_8    : MemRead.intAt? L.param 8 .w64 = some (paramInt L 8 .w64)
  hint_20   : MemRead.intAt? L.param 20 .w32 = some (paramInt L 20 .w32)
  hint_40   : MemRead.intAt? L.param 40 .w64 = some (paramInt L 40 .w64)
  hint_48   : MemRead.intAt? L.param 48 .w64 = some (paramInt L 48 .w64)
  hint_56   : MemRead.intAt? L.param 56 .w64 = some (paramInt L 56 .w64)
  hint_72   : MemRead.intAt? L.param 72 .w64 = some (paramInt L 72 .w64)
  hint_80   : MemRead.intAt? L.param 80 .w32 = some (paramInt L 80 .w32)
  hint_84   : MemRead.intAt? L.param 84 .w32 = some (paramInt L 84 .w32)
  hint_88   : MemRead.intAt? L.param 88 .w32 = some (paramInt L 88 .w32)
  hint_96   : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_104  : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64)
  hint_120  : MemRead.intAt? L.param 120 .w64 = some (paramInt L 120 .w64)
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  hint_152  : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  hint_160  : MemRead.intAt? L.param 160 .w64 = some (paramInt L 160 .w64)
  hint_200  : MemRead.intAt? L.param 200 .w64 = some (paramInt L 200 .w64)
  hint_208  : MemRead.intAt? L.param 208 .w64 = some (paramInt L 208 .w64)
  hint_216  : MemRead.intAt? L.param 216 .w64 = some (paramInt L 216 .w64)
  hint_224  : MemRead.intAt? L.param 224 .w64 = some (paramInt L 224 .w64)
  hint_288  : MemRead.intAt? L.param 288 .w32 = some (paramInt L 288 .w32)
  hB_eq     : paramInt L 0 .w32 = (B : ℤ)
  hB_lt     : (B : ℤ) ≤ 2 ^ 31 - 32
  hH_eq     : paramInt L 88 .w32 = (H : ℤ)
  hH_lt     : (H : ℤ) < 2 ^ 31
  hDv_eq    : paramInt L 20 .w32 = (Dv : ℤ)
  hDv_lt    : (Dv : ℤ) < 2 ^ 31
  hDv_mod4  : (Dv : ℤ) % 4 = 0
  h84_b     : signedBits .w32 (paramInt L 84 .w32) ≤ kMaxSplits
  htot_mul  : signedBits .w32 (paramInt L 80 .w32) * (H : ℤ) < 2 ^ 31
  hp8_al    : paramInt L 8 .w64 % 16 = 0
  hsOP0_al  : 4 ∣ signedBits .w64 (paramInt L 40 .w64)
  hsOP2_al  : 4 ∣ signedBits .w64 (paramInt L 48 .w64)
  hsOP3_al  : 4 ∣ signedBits .w64 (paramInt L 56 .w64)
  hp120_al  : paramInt L 120 .w64 % 16 = 0
  hsO0_al   : 4 ∣ signedBits .w64 (paramInt L 128 .w64)
  hsO2_al   : 4 ∣ signedBits .w64 (paramInt L 136 .w64)
  hp200_ne0 : paramInt L 200 .w64 ≠ 0
  hp200_b   : 0 ≤ paramInt L 200 .w64 ∧ paramInt L 200 .w64 < 2 ^ 64
  hp200_cap : paramInt L 200 .w64 + ((B : ℤ) + 1) * 4 ≤ 2 ^ 64
  hp208_b   : 0 ≤ paramInt L 208 .w64 ∧ paramInt L 208 .w64 < 2 ^ 64
  hp208_cap : paramInt L 208 .w64 ≠ 0 → paramInt L 208 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64
  hp216_b   : 0 ≤ paramInt L 216 .w64 ∧ paramInt L 216 .w64 < 2 ^ 64
  hp216_cap : paramInt L 216 .w64 ≠ 0 → paramInt L 216 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64
  hp224_b   : 0 ≤ paramInt L 224 .w64 ∧ paramInt L 224 .w64 < 2 ^ 64
  hp224_cap : paramInt L 224 .w64 ≠ 0 → paramInt L 224 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64
  hns_mem   : ∀ b : Fin B,
    (paramInt L 216 .w64 = 0 → paramInt L 84 .w32 = (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ kMaxSplits) ∧
    (paramInt L 216 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (numSplits b : ℤ)) ∧
      1 ≤ (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ kMaxSplits)
  hbMem_b   : ∀ b : Fin B, 0 ≤ bMemOf L M₀ b ∧ bMemOf L M₀ b < (B : ℤ)
  hbMem_eq0 : ∀ b : Fin B, paramInt L 224 .w64 = 0 → bMemOf L M₀ b = (b : ℤ)
  hbMem_eqnz : ∀ b : Fin B, paramInt L 224 .w64 ≠ 0 →
    MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (bMemOf L M₀ b)) ∧
    MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (bMemOf L M₀ b)
  hcu_mem : ∀ b : Fin B,
    MemRead.load M₀ (paramInt L 200 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (.int (cuStartOf L M₀ b)) ∧
    MemRead.intAt? M₀ (paramInt L 200 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (cuStartOf L M₀ b) ∧
    MemRead.load M₀ (paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4).toNat .w32 = some (.int (cuEndOf L M₀ b)) ∧
    MemRead.intAt? M₀ (paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4).toNat .w32 = some (cuEndOf L M₀ b) ∧
    0 ≤ cuStartOf L M₀ b ∧ cuStartOf L M₀ b ≤ cuEndOf L M₀ b ∧
    cuEndOf L M₀ b ≤ signedBits .w32 (paramInt L 80 .w32) ∧ cuEndOf L M₀ b < 2 ^ 31
  hseq_mem : ∀ b : Fin B,
    (paramInt L 208 .w64 = 0 → (seqlen_q b : ℤ) = cuEndOf L M₀ b - cuStartOf L M₀ b) ∧
    (paramInt L 208 .w64 ≠ 0 →
      MemRead.load M₀ (paramInt L 208 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (.int (seqlen_q b : ℤ)) ∧
      MemRead.intAt? M₀ (paramInt L 208 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (seqlen_q b : ℤ) ∧
      (seqlen_q b : ℤ) ≤ cuEndOf L M₀ b - cuStartOf L M₀ b)
  hlse_load : ∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
    let p : ℤ := paramInt L 72 .w64 +
      ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
       (i_f : ℤ) + cuStartOf L M₀ b) * 4
    0 ≤ p ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x)

theorem PreFactsVL.hseq_le_tot {kBM kBK kMS : ℕ} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL kBM kBK kMS L M₀ B H Dv seqlen_q numSplits) (b : Fin B) :
    (seqlen_q b : ℤ) ≤ signedBits .w32 (paramInt L 80 .w32) := by
  have hcu := F.hcu_mem b
  by_cases h208 : paramInt L 208 .w64 = 0
  · have := (F.hseq_mem b).1 h208; omega
  · have := (F.hseq_mem b).2 h208; omega

theorem PreFactsVL.hseq_lt {kBM kBK kMS : ℕ} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL kBM kBK kMS L M₀ B H Dv seqlen_q numSplits) (b : Fin B) :
    (seqlen_q b : ℤ) < 2 ^ 31 := by
  have hcu := F.hcu_mem b
  by_cases h208 : paramInt L 208 .w64 = 0
  · have := (F.hseq_mem b).1 h208; omega
  · have := (F.hseq_mem b).2 h208; omega

theorem PreFactsVL.hmax_idx_lt {kBM kBK kMS : ℕ} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL kBM kBK kMS L M₀ B H Dv seqlen_q numSplits) (b : Fin B) :
    (H : ℤ) * (seqlen_q b : ℤ) < 2 ^ 31 := by
  have hle := F.hseq_le_tot b
  have hmul : (seqlen_q b : ℤ) * (H : ℤ) ≤ signedBits .w32 (paramInt L 80 .w32) * (H : ℤ) :=
    mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  have := F.htot_mul; linarith

theorem PreFactsVL.hns_lt {kBM kBK kMS : ℕ} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL kBM kBK kMS L M₀ B H Dv seqlen_q numSplits) (b : Fin B) :
    (numSplits b : ℤ) ≤ kMS := by
  by_cases h216 : paramInt L 216 .w64 = 0
  · exact ((F.hns_mem b).1 h216).2
  · exact ((F.hns_mem b).2 h216).2.2

def reqParamsVL : List (ℕ × Width) :=
  [(0, Width.w32), (8, Width.w64), (20, Width.w32), (40, Width.w64),
   (48, Width.w64), (56, Width.w64), (72, Width.w64), (80, Width.w32),
   (84, Width.w32), (88, Width.w32), (96, Width.w64), (104, Width.w64),
   (120, Width.w64), (128, Width.w64), (136, Width.w64), (152, Width.w64),
   (160, Width.w64), (200, Width.w64), (208, Width.w64), (216, Width.w64),
   (224, Width.w64), (288, Width.w32)]

def allVLParams : List (ℕ × Width) :=
  [(0, Width.w32), (8, Width.w64), (20, Width.w32), (40, Width.w64),
   (48, Width.w64), (56, Width.w64), (72, Width.w64), (80, Width.w32),
   (84, Width.w32), (88, Width.w32), (96, Width.w64), (104, Width.w64),
   (120, Width.w64), (128, Width.w64), (136, Width.w64), (152, Width.w64),
   (160, Width.w64), (200, Width.w64), (208, Width.w64), (216, Width.w64),
   (224, Width.w64), (240, Width.w32), (244, Width.w32), (248, Width.w32),
   (252, Width.w8), (256, Width.w64), (264, Width.w64), (272, Width.w64),
   (280, Width.w64), (288, Width.w32)]

theorem launch_fits_of_cuda_vl {Sizes : Type} {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {fB fH fDv : Sizes → ℕ} {fSq fNs : (sz : Sizes) → Fin (fB sz) → ℕ} {sv : StateViews}
    {E : StructuralSummary} {L : Launch 𝕜}
    (hntid : E.ntid = 256)
    (hsub : E.params.all (fun p => p ∈ allVLParams) = true)
    (hL : CudaLaunchFits (MemSpec.of (𝕜 := 𝕜) (fun sz : Sizes =>
      @FlashAttnFwdCombine_spec 𝕜 _ _ _ (fB sz) (fH sz) (fDv sz) (fSq sz) (fNs sz))
      params binding ⟨256, 1, 1⟩ [] sv) L) :
    E.LaunchFits ⟨256, 1, 1⟩ L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [hntid]; rfl) ?_ hL
  let p0 : Param := ⟨cfg.pName, 0, 296⟩
  have hp0 : p0 ∈ params := by rw [cfg.hparams]; exact List.Mem.head _
  intro p hp
  have hmem : p ∈ allVLParams := of_decide_eq_true (List.all_eq_true.mp hsub p hp)
  dsimp only [allVLParams] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.b", _, 0, .int .w32 true, p0, cfg.hp_b, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_O_partial", _, 8, .pointer (.float .fp32), p0, cfg.hp_ptrOP, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_O_partial[1]", _, 20, .int .w32 true, p0, cfg.hp_sOP1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[0]", _, 40, .int .w64 true, p0, cfg.hp_stOP0, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[2]", _, 48, .int .w64 true, p0, cfg.hp_stOP2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[3]", _, 56, .int .w64 true, p0, cfg.hp_stOP3, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_LSE_partial", _, 72, .pointer (.float .fp32), p0, cfg.hp_ptrLP, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[0]", _, 80, .int .w32 true, p0, cfg.hp_sLP0, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[1]", _, 84, .int .w32 true, p0, cfg.hp_sLP1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[2]", _, 88, .int .w32 true, p0, cfg.hp_sLP2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[1]", _, 96, .int .w64 true, p0, cfg.hp_stLP1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[2]", _, 104, .int .w64 true, p0, cfg.hp_stLP2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_O", _, 120, .pointer (.float cfg.oFmt), p0, cfg.hp_ptrO, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[0]", _, 128, .int .w64 true, p0, cfg.hp_stO0, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[2]", _, 136, .int .w64 true, p0, cfg.hp_stO2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_LSE", _, 152, .pointer (.float .fp32), p0, cfg.hp_ptrLSE, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE[1]", _, 160, .int .w64 true, p0, cfg.hp_stLSE1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens", _, 200, .pointer (.int .w32 true), p0, cfg.hp_cu, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqused", _, 208, .pointer (.int .w32 true), p0, cfg.hp_seqused, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.num_splits_dynamic_ptr", _, 216, .pointer (.int .w32 true), p0, cfg.hp_nsPtr, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.varlen_batch_idx_ptr", _, 224, .pointer (.int .w32 true), p0, cfg.hp_vbPtr, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.b", _, 240, .int .w32 true, p0, cfg.hp_sched_b, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.num_heads", _, 244, .int .w32 true, p0, cfg.hp_sched_nh, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.num_heads_kv", _, 248, .int .w32 true, p0, cfg.hp_sched_nhkv, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.pack_gqa", _, 252, .bool, p0, cfg.hp_sched_pgqa, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.cu_seqlens_q", _, 256, .pointer (.int .w32 true), p0, cfg.hp_sched_cu, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.seqused_q", _, 264, .pointer (.int .w32 true), p0, cfg.hp_sched_su, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.prepare_seqlen_q_ptr", _, 272, .pointer (.int .w32 true), p0, cfg.hp_sched_prep, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.varlen_batch_idx_ptr", _, 280, .pointer (.int .w32 true), p0, cfg.hp_sched_vb, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"scheduler_params.algo", _, 288, .int .w32 false, p0, cfg.hp_sched_algo, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

private theorem lit0_ts : (Layout.Expr.lit 0).toString = "0" := by decide
private theorem lit1_ts : (Layout.Expr.lit 1).toString = "1" := by decide
private theorem lit2_ts : (Layout.Expr.lit 2).toString = "2" := by decide
private theorem lit3_ts : (Layout.Expr.lit 3).toString = "3" := by decide
private theorem lit4_ts : (Layout.Expr.lit 4).toString = "4" := by decide
private theorem get0_ts (s : String) : (Layout.Expr.get (.var s) (.lit 0)).toString = s ++ "[0]" := by
  rw [expr_get_var_toString, lit0_ts]; simp [String.append_assoc]
private theorem get1_ts (s : String) : (Layout.Expr.get (.var s) (.lit 1)).toString = s ++ "[1]" := by
  rw [expr_get_var_toString, lit1_ts]; simp [String.append_assoc]
private theorem get2_ts (s : String) : (Layout.Expr.get (.var s) (.lit 2)).toString = s ++ "[2]" := by
  rw [expr_get_var_toString, lit2_ts]; simp [String.append_assoc]
private theorem get3_ts (s : String) : (Layout.Expr.get (.var s) (.lit 3)).toString = s ++ "[3]" := by
  rw [expr_get_var_toString, lit3_ts]; simp [String.append_assoc]
private theorem get4_ts (s : String) : (Layout.Expr.get (.var s) (.lit 4)).toString = s ++ "[4]" := by
  rw [expr_get_var_toString, lit4_ts]; simp [String.append_assoc]

private theorem extract_ptr_cap {p n : ℤ} {Q : ExtReal 𝕜 → Prop}
    (h : (if ¬p = 0 then
        if ¬4 ∣ p then some (SrcValue.int (𝕜 := 𝕜) 0)
        else some (SrcValue.int (if p + n * 4 ≤ 18446744073709551616 then 1 else 0))
      else some (SrcValue.int 1)) = some (.int 1) ∨
      ∃ r, (if ¬p = 0 then
          if ¬4 ∣ p then some (SrcValue.int (𝕜 := 𝕜) 0)
          else some (SrcValue.int (if p + n * 4 ≤ 18446744073709551616 then 1 else 0))
        else some (SrcValue.int 1)) = some (.real r) ∧ Q r)
    (hnz : p ≠ 0) : p + n * 4 ≤ 2 ^ 64 := by
  simp only [hnz, not_false_eq_true, ↓reduceIte] at h
  by_cases h4 : ¬4 ∣ p
  · simp [h4] at h
  · simp only [h4, ↓reduceIte] at h
    rcases h with h | ⟨_, hc, _⟩
    · by_contra hgt
      have hnot : ¬ (p + n * 4 ≤ 18446744073709551616) := by omega
      simp [hnot] at h
    · simp at hc

private theorem eval_and_same_one {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr}
    (h : SrcValue.Same (Spec.Lowering.eval binding params L M₀ (a.and b)) (some (.int 1))) :
    Spec.Lowering.eval binding params L M₀ (a.and b) = some (.int 1) := by
  unfold Spec.Lowering.eval at h ⊢
  cases ha : Spec.Lowering.eval binding params L M₀ a with
  | none => simp [ha, SrcValue.Same] at h
  | some va =>
    cases hta : va.toInt with
    | none => simp [ha, hta, SrcValue.Same] at h
    | some x =>
      simp only [ha, hta, Option.bind_eq_bind, Option.bind_some] at h ⊢
      split_ifs at h ⊢ with hx
      · simp [SrcValue.Same] at h
      · cases hb : Spec.Lowering.eval binding params L M₀ b with
        | none => simp [hb, SrcValue.Same] at h
        | some vb =>
          cases htb : vb.toInt with
          | none => simp [hb, htb, SrcValue.Same] at h
          | some y =>
            simp only [hb, htb, Option.bind_some] at h ⊢
            split_ifs at h ⊢ with hy
            · rfl
            · simp [SrcValue.Same] at h

private theorem eval_and_right_nz {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr}
    (h : Spec.Lowering.eval binding params L M₀ (a.and b) = some (.int 1)) :
    ∃ y, (Spec.Lowering.eval binding params L M₀ b).bind (·.toInt) = some y ∧ y ≠ 0 := by
  unfold Spec.Lowering.eval at h
  cases ha : (Spec.Lowering.eval binding params L M₀ a) with
  | none => simp [ha] at h
  | some va =>
    cases hta : va.toInt with
    | none => simp [ha, hta] at h
    | some x =>
      simp only [ha, hta, Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h with hx
      · simp at h
      · cases hb : (Spec.Lowering.eval binding params L M₀ b) with
        | none => simp [hb] at h
        | some vb =>
          cases htb : vb.toInt with
          | none => simp [hb, htb] at h
          | some y =>
            simp only [hb, htb, Option.bind_some] at h
            exact ⟨y, by simp [htb], by split_ifs at h with hy <;> simp_all⟩

private theorem eval_and_right_int1 {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b c : Layout.Expr}
    (h : Spec.Lowering.eval binding params L M₀ (a.and (b.and c)) = some (.int 1)) :
    Spec.Lowering.eval binding params L M₀ (b.and c) = some (.int 1) := by
  obtain ⟨y, hy, hne⟩ := eval_and_right_nz h
  unfold Spec.Lowering.eval at hy ⊢
  cases hb : Spec.Lowering.eval binding params L M₀ b with
  | none => simp [hb] at hy
  | some vb =>
    cases htb : vb.toInt with
    | none => simp [hb, htb] at hy
    | some x =>
      simp only [hb, htb, Option.bind_eq_bind, Option.bind_some] at hy ⊢
      split_ifs at hy ⊢ with hx
      · simp [SrcValue.toInt] at hy; exact absurd hy.symm hne
      · cases hc : Spec.Lowering.eval binding params L M₀ c with
        | none => simp [hc] at hy
        | some vc =>
          cases htc : vc.toInt with
          | none => simp [hc, htc] at hy
          | some z =>
            simp only [hc, htc, Option.bind_some] at hy ⊢
            split_ifs at hy ⊢ with hz
            · rfl
            · simp [SrcValue.toInt] at hy; exact absurd hy.symm hne

private theorem eval_and_both_le {binding : Binding} {params : List Param} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {a b : Layout.Expr} {z : ℤ}
    (ha : Spec.Lowering.eval binding params L M₀ a = some (.int z))
    (hb : Spec.Lowering.eval binding params L M₀ b = some (.int z))
    (h : Spec.Lowering.eval binding params L M₀ ((Layout.Expr.le 0 a).and (Layout.Expr.le b 1)) = some (.int 1)) :
    0 ≤ z ∧ z ≤ 1 := by
  simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, ha, hb,
    Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, pure] at h
  split_ifs at h <;> simp_all

theorem launch_pre_facts_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜}
    {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    (hL : E.LaunchFits ⟨256, 1, 1⟩ L)
    (hM : MemIntFits M₀)
    (hreq : ∀ p ∈ reqParamsVL, p ∈ E.params ∧ E.isIntParam p.1 p.2 = true)
    (hpre : (LoweredSpec.of (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits)
      params binding L).pre s_st i_in M₀) :
    PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits := by
  have p0   := hL.intParam_facts (off := 0)   (w := .w32) (hreq (0, .w32)   (by decide)).1 (hreq (0, .w32)   (by decide)).2
  have p8   := hL.intParam_facts (off := 8)   (w := .w64) (hreq (8, .w64)   (by decide)).1 (hreq (8, .w64)   (by decide)).2
  have p20  := hL.intParam_facts (off := 20)  (w := .w32) (hreq (20, .w32)  (by decide)).1 (hreq (20, .w32)  (by decide)).2
  have p40  := hL.intParam_facts (off := 40)  (w := .w64) (hreq (40, .w64)  (by decide)).1 (hreq (40, .w64)  (by decide)).2
  have p48  := hL.intParam_facts (off := 48)  (w := .w64) (hreq (48, .w64)  (by decide)).1 (hreq (48, .w64)  (by decide)).2
  have p56  := hL.intParam_facts (off := 56)  (w := .w64) (hreq (56, .w64)  (by decide)).1 (hreq (56, .w64)  (by decide)).2
  have p72  := hL.intParam_facts (off := 72)  (w := .w64) (hreq (72, .w64)  (by decide)).1 (hreq (72, .w64)  (by decide)).2
  have p80  := hL.intParam_facts (off := 80)  (w := .w32) (hreq (80, .w32)  (by decide)).1 (hreq (80, .w32)  (by decide)).2
  have p84  := hL.intParam_facts (off := 84)  (w := .w32) (hreq (84, .w32)  (by decide)).1 (hreq (84, .w32)  (by decide)).2
  have p88  := hL.intParam_facts (off := 88)  (w := .w32) (hreq (88, .w32)  (by decide)).1 (hreq (88, .w32)  (by decide)).2
  have p96  := hL.intParam_facts (off := 96)  (w := .w64) (hreq (96, .w64)  (by decide)).1 (hreq (96, .w64)  (by decide)).2
  have p104 := hL.intParam_facts (off := 104) (w := .w64) (hreq (104, .w64) (by decide)).1 (hreq (104, .w64) (by decide)).2
  have p120 := hL.intParam_facts (off := 120) (w := .w64) (hreq (120, .w64) (by decide)).1 (hreq (120, .w64) (by decide)).2
  have p128 := hL.intParam_facts (off := 128) (w := .w64) (hreq (128, .w64) (by decide)).1 (hreq (128, .w64) (by decide)).2
  have p136 := hL.intParam_facts (off := 136) (w := .w64) (hreq (136, .w64) (by decide)).1 (hreq (136, .w64) (by decide)).2
  have p152 := hL.intParam_facts (off := 152) (w := .w64) (hreq (152, .w64) (by decide)).1 (hreq (152, .w64) (by decide)).2
  have p160 := hL.intParam_facts (off := 160) (w := .w64) (hreq (160, .w64) (by decide)).1 (hreq (160, .w64) (by decide)).2
  have p200 := hL.intParam_facts (off := 200) (w := .w64) (hreq (200, .w64) (by decide)).1 (hreq (200, .w64) (by decide)).2
  have p208 := hL.intParam_facts (off := 208) (w := .w64) (hreq (208, .w64) (by decide)).1 (hreq (208, .w64) (by decide)).2
  have p216 := hL.intParam_facts (off := 216) (w := .w64) (hreq (216, .w64) (by decide)).1 (hreq (216, .w64) (by decide)).2
  have p224 := hL.intParam_facts (off := 224) (w := .w64) (hreq (224, .w64) (by decide)).1 (hreq (224, .w64) (by decide)).2
  have p288 := hL.intParam_facts (off := 288) (w := .w32) (hreq (288, .w32) (by decide)).1 (hreq (288, .w32) (by decide)).2
  obtain ⟨hspec_pre, hlower⟩ := hpre
  have hB_lt : (B : ℤ) ≤ 2 ^ 31 - 32 := by have := hspec_pre.1; omega
  rw [cfg.hparams] at hlower
  dsimp only [LoweredSpec.of, FlashAttnFwdCombine_spec, Spec.Lowering.lower] at hlower
  clear hspec_pre
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hv_oacc, hv_lse, hv_seq, hv_ns, hv_B, hv_H, hv_Dv, hv_d4, hv_opA, hv_oA, hv_mS,
    hv_nsB, _hv_varlen, hv_cu, hv_p200, hv_p208, hv_p216, hv_p224, hv_mono, hv_used, hv_top,
    hv_vb, _hv_inj, _hv_sem, _hv_div, _hv_fdm, hv_ml, hv_sched, hv_gx, hv_g, _hv_blk, _hv_o, _hv_lse0⟩
  have halgo_01 : paramInt L 288 .w32 = 0 ∨ paramInt L 288 .w32 = 1 := by
    have h1 := hv_sched PUnit.unit
    simp only [absent_bool (𝕜 := 𝕜), srcValue_bool (𝕜 := 𝕜), Bool.false_eq_true, ↓reduceIte] at h1
    dsimp only [GetElem.getElem, Shape.at] at h1
    simp only [↓reduceIte] at h1
    have hvar : Spec.Lowering.eval binding [⟨cfg.pName, 0, 296⟩] L M₀ (.var "Varlen") = some (.int 1) := by
      simp [Spec.Lowering.eval, Spec.Lowering.srcVar, cfg.hVarlen]
    unfold Spec.Lowering.eval at h1
    simp only [hvar, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt,
      ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at h1
    have h1_eq := eval_and_same_one h1
    have h3 := eval_and_right_int1 (eval_and_right_int1 (eval_and_right_int1 (eval_and_right_int1
      (eval_and_right_int1 (eval_and_right_int1 (eval_and_right_int1 (eval_and_right_int1
        (eval_and_right_int1 h1_eq))))))))
    have halgo_ev : Spec.Lowering.eval binding [⟨cfg.pName, 0, 296⟩] L M₀ (.var "scheduler_params.algo") =
        some (.int (paramInt L 288 .w32)) := by
      simp only [Spec.Lowering.eval, Spec.Lowering.srcVar, Spec.Lowering.read, cfg.hp_sched_algo,
        List.find?, beq_self_eq_true, Option.bind_eq_bind, Option.bind_some, SrcType.ptxWidth]
      norm_num
      simp only [p288.1, Option.bind_some, SrcType.decode]
    have ⟨h0, hle1⟩ := eval_and_both_le halgo_ev halgo_ev h3
    omega
  clear _hv_oacc _hv_varlen _hv_inj _hv_sem _hv_div _hv_fdm hv_sched _hv_blk _hv_o _hv_lse0
  have hBM0 : (cfg.kBlockM : ℤ) ≠ 0 := by have := cfg.hkBlockM; omega
  have hBK0 : (cfg.kBlockK : ℤ) ≠ 0 := by have := cfg.hkBlockK; omega
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
    get0_ts, get1_ts, get2_ts, get3_ts, get4_ts,
    String.reduceAppend, Option.isSome_some, beq_self_eq_true,
    cfg.hVarlen, cfg.hBM, cfg.hBK, cfg.hMaxSplits, cfg.hElemsLoad, cfg.hMaxThr,
    cfg.hGridX, cfg.hGridY, cfg.hGridZ, cfg.hBlkX, cfg.hBlkY, cfg.hBlkZ,
    cfg.hp_b, cfg.hp_ptrOP, cfg.hp_sOP1, cfg.hp_stOP0, cfg.hp_stOP1, cfg.hp_stOP2, cfg.hp_stOP3, cfg.hp_stOP4,
    cfg.hp_ptrLP, cfg.hp_sLP0, cfg.hp_sLP1, cfg.hp_sLP2, cfg.hp_stLP0, cfg.hp_stLP1, cfg.hp_stLP2, cfg.hp_stLP3,
    cfg.hp_ptrO, cfg.hp_stO0, cfg.hp_stO1, cfg.hp_stO2, cfg.hp_stO3,
    cfg.hp_ptrLSE, cfg.hp_stLSE0, cfg.hp_stLSE1, cfg.hp_stLSE2,
    cfg.hp_cu, cfg.hp_seqused, cfg.hp_nsPtr, cfg.hp_vbPtr,
    cfg.hp_sched_algo,
    p0.2.1, p8.2.1, p20.2.1, p40.2.1, p48.2.1, p56.2.1,
    p80.2.1, p84.2.1, p88.2.1, p120.2.1, p128.2.1, p136.2.1,
    p200.2.1, p208.2.1, p216.2.1, p224.2.1, p288.2.1, hBM0, hBK0]
    at hv_B hv_H hv_Dv hv_d4 hv_opA hv_oA hv_mS hv_cu hv_p200 hv_p208 hv_p216 hv_p224 hv_ml hv_g
  obtain ⟨_, hB_eq⟩ := Common.signedBits_eq_of_nonneg p0.2.2.1 p0.2.2.2 (Nat.cast_nonneg _) hv_B
  obtain ⟨hH_lt31, hH_eq⟩ := Common.signedBits_eq_of_nonneg p88.2.2.1 p88.2.2.2 (Nat.cast_nonneg _) hv_H
  obtain ⟨hDv_lt31, hDv_eq⟩ := Common.signedBits_eq_of_nonneg p20.2.2.1 p20.2.2.2 (Nat.cast_nonneg _) hv_Dv
  have hDv_mod4 : (Dv : ℤ) % 4 = 0 := by rw [hv_Dv] at hv_d4; exact Int.emod_eq_zero_of_dvd hv_d4
  have h84_b : signedBits .w32 (paramInt L 84 .w32) ≤ cfg.kMaxSplits := hv_mS
  have htot_mul : signedBits .w32 (paramInt L 80 .w32) * (H : ℤ) < 2 ^ 31 := by
    rw [← hv_H]; exact hv_ml
  have ⟨hp8_al, hsOP0_al, hsOP2_al, hsOP3_al⟩ :
      paramInt L 8 .w64 % 16 = 0 ∧ 4 ∣ signedBits .w64 (paramInt L 40 .w64) ∧
      4 ∣ signedBits .w64 (paramInt L 48 .w64) ∧ 4 ∣ signedBits .w64 (paramInt L 56 .w64) := by
    rcases hv_opA with ⟨h1, h2, h3, h4, _⟩ | ⟨h1, h2, h3, h4, _⟩ <;>
      exact ⟨Int.emod_eq_zero_of_dvd h1, h2, h3, h4⟩
  have ⟨hp120_al, hsO0_al, hsO2_al⟩ :
      paramInt L 120 .w64 % 16 = 0 ∧ 4 ∣ signedBits .w64 (paramInt L 128 .w64) ∧
      4 ∣ signedBits .w64 (paramInt L 136 .w64) := by
    rcases hv_oA with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩ <;>
      exact ⟨Int.emod_eq_zero_of_dvd h1, h2, h3⟩
  have hp200_ne0 : paramInt L 200 .w64 ≠ 0 := by
    intro hz; simp [hz] at hv_cu
  have hp200_cap : paramInt L 200 .w64 + ((B : ℤ) + 1) * 4 ≤ 2 ^ 64 :=
    extract_ptr_cap hv_p200 hp200_ne0
  have hp208_cap : paramInt L 208 .w64 ≠ 0 → paramInt L 208 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64 :=
    extract_ptr_cap hv_p208
  have hp216_cap : paramInt L 216 .w64 ≠ 0 → paramInt L 216 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64 :=
    extract_ptr_cap hv_p216
  have hp224_cap : paramInt L 224 .w64 ≠ 0 → paramInt L 224 .w64 + (B : ℤ) * 4 ≤ 2 ^ 64 :=
    extract_ptr_cap hv_p224
  clear hv_d4 hv_opA hv_oA hv_mS hv_cu hv_p200 hv_p208 hv_p216 hv_p224 hv_ml
  have hgy : (L.nctaid.y : ℤ) = ((Dv : ℤ) + (cfg.kBlockK - 1 : ℕ)) / cfg.kBlockK := by
    have h := hv_g.2.1; rw [hv_Dv] at h
    rw [Int.tdiv_eq_ediv_of_nonneg (by have := cfg.hkBlockK; omega)] at h
    have heq : (Dv : ℤ) + (cfg.kBlockK : ℤ) - 1 = (Dv : ℤ) + ((cfg.kBlockK - 1 : ℕ) : ℤ) := by
      have := cfg.hkBlockK; omega
    rw [heq] at h; exact h
  have hgz_algo0 : paramInt L 288 .w32 = 0 → L.nctaid.z = B := by
    intro h0; have h := hv_g.2.2; simp only [h0, zero_ne_one, ↓reduceIte, hv_B] at h; omega
  have hgz_algo1 : paramInt L 288 .w32 = 1 → L.nctaid.z = 1 := by
    intro h1; have h := hv_g.2.2; simp only [h1, ↓reduceIte] at h; omega
  clear hv_g hv_Dv
  have hns_mem : ∀ b : Fin B,
      (paramInt L 216 .w64 = 0 → paramInt L 84 .w32 = (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ cfg.kMaxSplits) ∧
      (paramInt L 216 .w64 ≠ 0 →
        MemRead.load M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (numSplits b : ℤ)) ∧
        1 ≤ (numSplits b : ℤ) ∧ (numSplits b : ℤ) ≤ cfg.kMaxSplits) := by
    intro b
    have h1 := hv_ns ⟨b, PUnit.unit⟩
    have h2 := hv_nsB ⟨b, PUnit.unit⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get1_ts,
      String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
      cfg.hp_nsPtr, cfg.hp_sLP1, cfg.hp_nsPtr_none, p84.2.1, p216.2.1] at h1 h2
    constructor
    · intro hz
      simp only [hz, not_true_eq_false, ↓reduceIte] at h1
      rcases h1 with h1 | ⟨_, hc, _⟩
      swap; · cases hc
      simp only [Option.some.injEq, SrcValue.int.injEq] at h1
      obtain ⟨_, heq⟩ := Common.signedBits_eq_of_nonneg p84.2.2.1 p84.2.2.2 (Nat.cast_nonneg _) h1
      exact ⟨heq, by omega⟩
    · intro hnz
      have hge0 : 0 ≤ paramInt L 216 .w64 + (b : ℤ) * 4 := by have := p216.2.2.1; omega
      simp only [hnz, not_false_eq_true, ↓reduceIte, not_lt.mpr hge0] at h1 h2
      cases hm : MemRead.load M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 with
      | none => simp [MemRead.intAt?, hm] at h1
      | some val =>
        cases val with
        | num _ _ | pair _ _ => simp [MemRead.intAt?, hm] at h1
        | int v =>
          have hint_m : MemRead.intAt? M₀ (paramInt L 216 .w64 + (b : ℤ) * 4).toNat .w32 = some v := by
            simp [MemRead.intAt?, hm]
          simp only [hint_m, Option.map_some, Option.bind_some] at h1 h2
          rcases h1 with h1 | ⟨_, hc, _⟩
          swap; · cases hc
          rcases h2 with h2 | ⟨_, hc, _⟩
          swap; · split_ifs at hc <;> cases hc
          simp only [Option.some.injEq, SrcValue.int.injEq] at h1
          obtain ⟨hv0, hv32⟩ := hM _ _ v hm
          obtain ⟨_, hveq⟩ := Common.signedBits_eq_of_nonneg hv0 hv32 (Nat.cast_nonneg _) h1
          have hlo : 1 ≤ signedBits .w32 v := by
            split_ifs at h2 <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h2 <;> omega
          have hhi : signedBits .w32 v ≤ cfg.kMaxSplits := by
            split_ifs at h2 <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h2 <;> omega
          exact ⟨by rw [hveq], by omega, by omega⟩
  have hbMem_all : ∀ b : Fin B, (0 ≤ bMemOf L M₀ b ∧ bMemOf L M₀ b < (B : ℤ)) ∧
      (paramInt L 224 .w64 = 0 → bMemOf L M₀ b = (b : ℤ)) ∧
      (paramInt L 224 .w64 ≠ 0 →
        MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (.int (bMemOf L M₀ b)) ∧
        MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some (bMemOf L M₀ b)) := by
    intro b
    by_cases h224 : paramInt L 224 .w64 = 0
    · have hbm : bMemOf L M₀ b = (b : ℤ) := by unfold bMemOf; simp [h224]
      rw [hbm]; exact ⟨⟨Nat.cast_nonneg _, Nat.cast_lt.mpr b.isLt⟩, fun _ => rfl, fun h => absurd h224 h⟩
    · have h := hv_vb ⟨b, PUnit.unit⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, Option.isSome_some,
        beq_self_eq_true, Bool.false_eq_true, cfg.hp_b, cfg.hp_vbPtr, cfg.hp_vbPtr_none, p0.2.1, p224.2.1, h224] at h
      have hge0 : 0 ≤ paramInt L 224 .w64 + (b : ℤ) * 4 := by have := p224.2.2.1; omega
      simp only [not_lt.mpr hge0, ↓reduceIte] at h
      cases hm : MemRead.load M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 with
      | none => simp [MemRead.intAt?, hm] at h
      | some val =>
        cases val with
        | num _ _ | pair _ _ => simp [MemRead.intAt?, hm] at h
        | int v =>
          have hint_m : MemRead.intAt? M₀ (paramInt L 224 .w64 + (b : ℤ) * 4).toNat .w32 = some v := by
            simp [MemRead.intAt?, hm]
          simp only [hint_m, Option.map_some, Option.bind_some] at h
          rcases h with h | ⟨_, hc, _⟩
          swap; · split_ifs at hc <;> cases hc
          obtain ⟨hv0, hv32⟩ := hM _ _ v hm
          have hlo : 0 ≤ signedBits .w32 v := by
            split_ifs at h <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h <;> omega
          have hhi : signedBits .w32 v < (B : ℤ) := by
            split_ifs at h <;> simp only [Option.some.injEq, SrcValue.int.injEq, one_ne_zero, zero_ne_one] at h <;> omega
          obtain ⟨_, hveq⟩ := Common.signedBits_eq_of_nonneg hv0 hv32 hlo rfl
          rw [← hveq] at hlo hhi
          have hbm : bMemOf L M₀ b = v := by unfold bMemOf; simp [h224, hint_m]
          rw [hbm]
          exact ⟨⟨hlo, hhi⟩, fun h0 => absurd h0 h224, fun _ => ⟨rfl, hint_m⟩⟩
  have hbMem_b := fun b => (hbMem_all b).1
  have hbMem_eq0 := fun b => (hbMem_all b).2.1
  have hbMem_eqnz := fun b => (hbMem_all b).2.2
  have hcu_by_idx : ∀ k : Fin B,
      ∃ s e : ℤ,
        MemRead.load M₀ (paramInt L 200 .w64 + (k : ℤ) * 4).toNat .w32 = some (.int s) ∧
        MemRead.intAt? M₀ (paramInt L 200 .w64 + (k : ℤ) * 4).toNat .w32 = some s ∧
        MemRead.load M₀ (paramInt L 200 .w64 + ((k : ℤ) + 1) * 4).toNat .w32 = some (.int e) ∧
        MemRead.intAt? M₀ (paramInt L 200 .w64 + ((k : ℤ) + 1) * 4).toNat .w32 = some e ∧
        0 ≤ s ∧ s ≤ e ∧ e ≤ signedBits .w32 (paramInt L 80 .w32) ∧ e < 2 ^ 31 := by
    intro k
    have hmo := hv_mono ⟨k, PUnit.unit⟩
    have htp := hv_top ⟨k, PUnit.unit⟩
    have hge0 : 0 ≤ paramInt L 200 .w64 + (k : ℤ) * 4 := by have := p200.2.2.1; omega
    have hge1 : 0 ≤ paramInt L 200 .w64 + ((k : ℤ) + 1) * 4 := by have := p200.2.2.1; omega
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get0_ts,
      String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
      not_lt.mpr hge0, not_lt.mpr hge1, hp200_ne0,
      cfg.hp_cu, cfg.hp_cu_none, cfg.hp_seqused, cfg.hp_seqused_none, cfg.hp_sLP0,
      p80.2.1, p200.2.1, p208.2.1] at hmo htp
    cases hms : MemRead.load M₀ (paramInt L 200 .w64 + (k : ℤ) * 4).toNat .w32 with
    | none => simp [MemRead.intAt?, hms] at hmo
    | some vals =>
      cases vals with
      | num _ _ | pair _ _ => simp [MemRead.intAt?, hms] at hmo
      | int vs =>
        have hints : MemRead.intAt? M₀ (paramInt L 200 .w64 + (k : ℤ) * 4).toNat .w32 = some vs := by
          simp [MemRead.intAt?, hms]
        cases hme : MemRead.load M₀ (paramInt L 200 .w64 + ((k : ℤ) + 1) * 4).toNat .w32 with
        | none => simp [MemRead.intAt?, hme] at htp
        | some vale =>
          cases vale with
          | num _ _ | pair _ _ => simp [MemRead.intAt?, hme] at htp
          | int ve =>
            have hinte : MemRead.intAt? M₀ (paramInt L 200 .w64 + ((k : ℤ) + 1) * 4).toNat .w32 = some ve := by
              simp [MemRead.intAt?, hme]
            simp only [hints, hinte, Option.map_some, Option.bind_some] at hmo htp
            obtain ⟨hvs0, hvs32⟩ := hM _ _ vs hms
            obtain ⟨hve0, hve32⟩ := hM _ _ ve hme
            have hs0 : 0 ≤ signedBits .w32 vs := by
              by_contra hn
              simp only [hn, ↓reduceIte, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
                zero_ne_one, reduceCtorEq, false_and, exists_false, or_self] at hmo
            have hse : signedBits .w32 vs ≤ signedBits .w32 ve := by
              by_contra hn
              simp only [hs0, hn, ↓reduceIte, one_ne_zero, not_true_eq_false, Option.bind_some,
                Option.some.injEq, SrcValue.int.injEq, zero_ne_one, reduceCtorEq, false_and,
                exists_false, or_self] at hmo
            have het : signedBits .w32 ve ≤ signedBits .w32 (paramInt L 80 .w32) := by
              by_contra hn
              simp only [hn, ↓reduceIte, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
                zero_ne_one, reduceCtorEq, false_and, exists_false, or_self] at htp
            obtain ⟨_, hvseq⟩ := Common.signedBits_eq_of_nonneg hvs0 hvs32 hs0 rfl
            obtain ⟨hvelt, hveeq⟩ := Common.signedBits_eq_of_nonneg hve0 hve32 (by omega) rfl
            rw [← hvseq] at hs0 hse
            rw [← hveeq] at hse het
            exact ⟨vs, ve, rfl, hints, rfl, hinte, hs0, hse, het, by simpa [Width.bits] using hvelt⟩
  have hcu_mem : ∀ b : Fin B,
      MemRead.load M₀ (paramInt L 200 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (.int (cuStartOf L M₀ b)) ∧
      MemRead.intAt? M₀ (paramInt L 200 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (cuStartOf L M₀ b) ∧
      MemRead.load M₀ (paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4).toNat .w32 = some (.int (cuEndOf L M₀ b)) ∧
      MemRead.intAt? M₀ (paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4).toNat .w32 = some (cuEndOf L M₀ b) ∧
      0 ≤ cuStartOf L M₀ b ∧ cuStartOf L M₀ b ≤ cuEndOf L M₀ b ∧
      cuEndOf L M₀ b ≤ signedBits .w32 (paramInt L 80 .w32) ∧ cuEndOf L M₀ b < 2 ^ 31 := by
    intro b
    have hbm := hbMem_b b
    let k : Fin B := ⟨(bMemOf L M₀ b).toNat, by omega⟩
    have hk : (k : ℤ) = bMemOf L M₀ b := by dsimp [k]; omega
    obtain ⟨s, e, hms, hints, hme, hinte, hs0, hse, het, helt⟩ := hcu_by_idx k
    rw [hk] at hms hints hme hinte
    have hcs : cuStartOf L M₀ b = s := by unfold cuStartOf; simp [hints]
    have hce : cuEndOf L M₀ b = e := by unfold cuEndOf; simp [hinte]
    rw [hcs, hce]
    exact ⟨hms, hints, hme, hinte, hs0, hse, het, helt⟩
  have hseq_mem : ∀ b : Fin B,
      (paramInt L 208 .w64 = 0 → (seqlen_q b : ℤ) = cuEndOf L M₀ b - cuStartOf L M₀ b) ∧
      (paramInt L 208 .w64 ≠ 0 →
        MemRead.load M₀ (paramInt L 208 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (.int (seqlen_q b : ℤ)) ∧
        MemRead.intAt? M₀ (paramInt L 208 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some (seqlen_q b : ℤ) ∧
        (seqlen_q b : ℤ) ≤ cuEndOf L M₀ b - cuStartOf L M₀ b) := by
    intro b
    have hsq := hv_seq ⟨b, PUnit.unit⟩
    have hbm := hbMem_b b
    have hcu := hcu_mem b
    have hge0_cu : 0 ≤ paramInt L 200 .w64 + bMemOf L M₀ b * 4 := by have := p200.2.2.1; omega
    have hge1_cu : 0 ≤ paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4 := by have := p200.2.2.1; omega
    have hcs_sb : signedBits .w32 (cuStartOf L M₀ b) = cuStartOf L M₀ b := signedBits_w32_of_lt (by omega)
    have hce_sb : signedBits .w32 (cuEndOf L M₀ b) = cuEndOf L M₀ b := signedBits_w32_of_lt hcu.2.2.2.2.2.2.2
    have hbm_sb : signedBits .w32 (bMemOf L M₀ b) = bMemOf L M₀ b := signedBits_w32_of_lt (by omega)
    have hsq_red : (if ¬paramInt L 208 .w64 = 0 then
        if paramInt L 208 .w64 + bMemOf L M₀ b * 4 < 0 then none
        else Option.map (fun bits => SrcValue.int (𝕜 := 𝕜) (signedBits .w32 bits))
          (MemRead.intAt? M₀ (paramInt L 208 .w64 + bMemOf L M₀ b * 4).toNat .w32)
      else some (SrcValue.int (𝕜 := 𝕜) (cuEndOf L M₀ b - cuStartOf L M₀ b))) =
        some (SrcValue.int (𝕜 := 𝕜) (seqlen_q b : ℤ)) := by
      by_cases h224 : paramInt L 224 .w64 = 0
      · have hbm0 := hbMem_eq0 b h224
        rw [hbm0] at hge0_cu hge1_cu hcu ⊢
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get0_ts,
          String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge0_cu, not_lt.mpr hge1_cu, hp200_ne0, h224,
          cfg.hVarlen, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_seqused, cfg.hp_seqused_none,
          cfg.hp_vbPtr, cfg.hp_sLP0, p80.2.1, p200.2.1, p208.2.1, p224.2.1,
          hcu.2.1, hcu.2.2.2.1, hcs_sb, hce_sb] at hsq
        rcases hsq with hsq | ⟨_, hc, _⟩
        · exact hsq
        · split_ifs at hc <;> simp [Option.map_eq_some_iff] at hc
      · have hge_vb : 0 ≤ paramInt L 224 .w64 + (b : ℤ) * 4 := by have := p224.2.2.1; omega
        have hint_vb := (hbMem_eqnz b h224).2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get0_ts,
          String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge_vb, not_lt.mpr hge0_cu, not_lt.mpr hge1_cu, hp200_ne0, h224,
          cfg.hVarlen, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_seqused, cfg.hp_seqused_none,
          cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_sLP0, p80.2.1, p200.2.1, p208.2.1, p224.2.1,
          hint_vb, hbm_sb, hcu.2.1, hcu.2.2.2.1, hcs_sb, hce_sb] at hsq
        rcases hsq with hsq | ⟨_, hc, _⟩
        · exact hsq
        · split_ifs at hc <;> simp [Option.map_eq_some_iff] at hc
    constructor
    · intro hz; simp only [hz, not_true_eq_false, ↓reduceIte, Option.some.injEq, SrcValue.int.injEq] at hsq_red; exact hsq_red.symm
    · intro hnz
      have hge_su : 0 ≤ paramInt L 208 .w64 + bMemOf L M₀ b * 4 := by have := p208.2.2.1; omega
      simp only [hnz, not_false_eq_true, ↓reduceIte, not_lt.mpr hge_su] at hsq_red
      cases hmsu : MemRead.load M₀ (paramInt L 208 .w64 + bMemOf L M₀ b * 4).toNat .w32 with
      | none => simp [MemRead.intAt?, hmsu] at hsq_red
      | some val =>
        cases val with
        | num _ _ | pair _ _ => simp [MemRead.intAt?, hmsu] at hsq_red
        | int v =>
          have hint_su : MemRead.intAt? M₀ (paramInt L 208 .w64 + bMemOf L M₀ b * 4).toNat .w32 = some v := by
            simp [MemRead.intAt?, hmsu]
          simp only [hint_su, Option.map_some, Option.some.injEq, SrcValue.int.injEq] at hsq_red
          obtain ⟨hv0, hv32⟩ := hM _ _ v hmsu
          obtain ⟨_, hveq⟩ := Common.signedBits_eq_of_nonneg hv0 hv32 (Nat.cast_nonneg _) hsq_red
          let k : Fin B := ⟨(bMemOf L M₀ b).toNat, by omega⟩
          have hk : (k : ℤ) = bMemOf L M₀ b := by dsimp [k]; omega
          have hu := hv_used ⟨k, PUnit.unit⟩
          rw [← hk] at hge0_cu hge1_cu hge_su hint_su hcu
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
            String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
            not_lt.mpr hge0_cu, not_lt.mpr hge1_cu, not_lt.mpr hge_su, hp200_ne0, hnz,
            cfg.hp_cu, cfg.hp_cu_none, cfg.hp_seqused, cfg.hp_seqused_none,
            p200.2.1, p208.2.1, hcu.2.1, hcu.2.2.2.1, hint_su, hcs_sb, hce_sb] at hu
          have hle : signedBits .w32 v ≤ cuEndOf L M₀ b - cuStartOf L M₀ b := hu
          rw [hsq_red] at hle
          exact ⟨by rw [hveq], by rw [hk, hveq] at hint_su; exact hint_su, hle⟩
  have hgx_algo0 : paramInt L 288 .w32 = 0 → ∀ b : Fin B,
      (seqlen_q b : ℤ) * (H : ℤ) ≤ (L.nctaid.x : ℤ) * cfg.kBlockM := by
    intro h0 b
    have h := hv_gx ⟨b, PUnit.unit⟩
    have hbm := hbMem_b b
    have hcu := hcu_mem b
    have hge0_cu : 0 ≤ paramInt L 200 .w64 + bMemOf L M₀ b * 4 := by have := p200.2.2.1; omega
    have hge1_cu : 0 ≤ paramInt L 200 .w64 + (bMemOf L M₀ b + 1) * 4 := by have := p200.2.2.1; omega
    have hcs_sb : signedBits .w32 (cuStartOf L M₀ b) = cuStartOf L M₀ b := signedBits_w32_of_lt (by omega)
    have hce_sb : signedBits .w32 (cuEndOf L M₀ b) = cuEndOf L M₀ b := signedBits_w32_of_lt hcu.2.2.2.2.2.2.2
    have hbm_sb : signedBits .w32 (bMemOf L M₀ b) = bMemOf L M₀ b := signedBits_w32_of_lt (by omega)
    by_cases h208 : paramInt L 208 .w64 = 0
    · have hsq_eq := (hseq_mem b).1 h208
      by_cases h224 : paramInt L 224 .w64 = 0
      · have hbm0 := hbMem_eq0 b h224
        rw [hbm0] at hge0_cu hge1_cu hcu
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get2_ts,
          String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge0_cu, not_lt.mpr hge1_cu, h0, h208, h224,
          cfg.hVarlen, cfg.hBM, cfg.hGridX, cfg.hp_sched_algo, cfg.hp_seqused, cfg.hp_cu, cfg.hp_cu_none,
          cfg.hp_vbPtr, cfg.hp_sLP2, p88.2.1, p200.2.1, p208.2.1, p224.2.1, p288.2.1,
          hcu.2.1, hcu.2.2.2.1, hcs_sb, hce_sb, hv_H] at h
        rw [hsq_eq]; exact h
      · have hge_vb : 0 ≤ paramInt L 224 .w64 + (b : ℤ) * 4 := by have := p224.2.2.1; omega
        have hint_vb := (hbMem_eqnz b h224).2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get2_ts,
          String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge_vb, not_lt.mpr hge0_cu, not_lt.mpr hge1_cu, h0, h208, h224,
          cfg.hVarlen, cfg.hBM, cfg.hGridX, cfg.hp_sched_algo, cfg.hp_seqused, cfg.hp_cu, cfg.hp_cu_none,
          cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_sLP2, p88.2.1, p200.2.1, p208.2.1, p224.2.1, p288.2.1,
          hint_vb, hbm_sb, hcu.2.1, hcu.2.2.2.1, hcs_sb, hce_sb, hv_H] at h
        rw [hsq_eq]; exact h
    · have hge_su : 0 ≤ paramInt L 208 .w64 + bMemOf L M₀ b * 4 := by have := p208.2.2.1; omega
      have hsu := (hseq_mem b).2 h208
      have hsq_sb : signedBits .w32 (seqlen_q b : ℤ) = (seqlen_q b : ℤ) :=
        signedBits_w32_of_lt (by omega)
      by_cases h224 : paramInt L 224 .w64 = 0
      · have hbm0 := hbMem_eq0 b h224
        rw [hbm0] at hge_su hsu
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get2_ts,
          String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge_su, h0, h208, h224,
          cfg.hVarlen, cfg.hBM, cfg.hGridX, cfg.hp_sched_algo, cfg.hp_seqused, cfg.hp_seqused_none,
          cfg.hp_vbPtr, cfg.hp_sLP2, p88.2.1, p208.2.1, p224.2.1, p288.2.1,
          hsu.2.1, hsq_sb, hv_H] at h
        exact h
      · have hge_vb : 0 ≤ paramInt L 224 .w64 + (b : ℤ) * 4 := by have := p224.2.2.1; omega
        have hint_vb := (hbMem_eqnz b h224).2
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, get2_ts,
          String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge_vb, not_lt.mpr hge_su, h0, h208, h224,
          cfg.hVarlen, cfg.hBM, cfg.hGridX, cfg.hp_sched_algo, cfg.hp_seqused, cfg.hp_seqused_none,
          cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_sLP2, p88.2.1, p208.2.1, p224.2.1, p288.2.1,
          hint_vb, hbm_sb, hsu.2.1, hsq_sb, hv_H] at h
        exact h
  have hlse_load : ∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
      let p : ℤ := paramInt L 72 .w64 +
        ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
         (i_f : ℤ) + cuStartOf L M₀ b) * 4
      0 ≤ p ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x) := by
    intro b s_f h_f i_f
    have h := hv_lse ⟨b, s_f, h_f, i_f, PUnit.unit⟩
    have hbm := hbMem_b b
    have hcu := hcu_mem b
    have hge0_cu : 0 ≤ paramInt L 200 .w64 + bMemOf L M₀ b * 4 := by have := p200.2.2.1; omega
    have hcs_sb : signedBits .w32 (cuStartOf L M₀ b) = cuStartOf L M₀ b := signedBits_w32_of_lt (by omega)
    have hbm_sb : signedBits .w32 (bMemOf L M₀ b) = bMemOf L M₀ b := signedBits_w32_of_lt (by omega)
    by_cases h224 : paramInt L 224 .w64 = 0
    · have hbm0 := hbMem_eq0 b h224
      rw [hbm0] at hge0_cu hcu
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
        get1_ts, get2_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge0_cu, hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_stLP1, cfg.hp_stLP2,
        p72.2.1, p96.2.1, p104.2.1, p200.2.1, p224.2.1, hcu.2.1, hcs_sb] at h
      exact ⟨h.1, _, h.2⟩
    · have hge_vb : 0 ≤ paramInt L 224 .w64 + (b : ℤ) * 4 := by have := p224.2.2.1; omega
      have hint_vb := (hbMem_eqnz b h224).2
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt,
        get1_ts, get2_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge_vb, not_lt.mpr hge0_cu, hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_vbPtr_none,
        cfg.hp_stLP1, cfg.hp_stLP2, p72.2.1, p96.2.1, p104.2.1, p200.2.1, p224.2.1,
        hint_vb, hbm_sb, hcu.2.1, hcs_sb] at h
      exact ⟨h.1, _, h.2⟩
  exact {
    hntid := hL.1, hgy := hgy, halgo_01 := halgo_01, hgz_algo0 := hgz_algo0, hgz_algo1 := hgz_algo1,
    hgx_algo0 := hgx_algo0,
    hload_0 := p0.1, hload_8 := p8.1, hload_20 := p20.1, hload_40 := p40.1, hload_48 := p48.1,
    hload_56 := p56.1, hload_72 := p72.1, hload_80 := p80.1, hload_84 := p84.1, hload_88 := p88.1,
    hload_96 := p96.1, hload_104 := p104.1, hload_120 := p120.1, hload_128 := p128.1,
    hload_136 := p136.1, hload_152 := p152.1, hload_160 := p160.1, hload_200 := p200.1,
    hload_208 := p208.1, hload_216 := p216.1, hload_224 := p224.1, hload_288 := p288.1,
    hint_0 := p0.2.1, hint_8 := p8.2.1, hint_20 := p20.2.1, hint_40 := p40.2.1, hint_48 := p48.2.1,
    hint_56 := p56.2.1, hint_72 := p72.2.1, hint_80 := p80.2.1, hint_84 := p84.2.1, hint_88 := p88.2.1,
    hint_96 := p96.2.1, hint_104 := p104.2.1, hint_120 := p120.2.1, hint_128 := p128.2.1,
    hint_136 := p136.2.1, hint_152 := p152.2.1, hint_160 := p160.2.1, hint_200 := p200.2.1,
    hint_208 := p208.2.1, hint_216 := p216.2.1, hint_224 := p224.2.1, hint_288 := p288.2.1,
    hB_eq := hB_eq, hB_lt := hB_lt, hH_eq := hH_eq,
    hH_lt := by rw [← hH_eq]; simpa [Width.bits] using hH_lt31,
    hDv_eq := hDv_eq, hDv_lt := by rw [← hDv_eq]; simpa [Width.bits] using hDv_lt31,
    hDv_mod4 := hDv_mod4, h84_b := h84_b, htot_mul := htot_mul,
    hp8_al := hp8_al, hsOP0_al := hsOP0_al, hsOP2_al := hsOP2_al, hsOP3_al := hsOP3_al,
    hp120_al := hp120_al, hsO0_al := hsO0_al, hsO2_al := hsO2_al,
    hp200_ne0 := hp200_ne0, hp200_b := p200.2.2, hp200_cap := hp200_cap,
    hp208_b := p208.2.2, hp208_cap := hp208_cap,
    hp216_b := p216.2.2, hp216_cap := hp216_cap,
    hp224_b := p224.2.2, hp224_cap := hp224_cap,
    hns_mem := hns_mem, hbMem_b := hbMem_b, hbMem_eq0 := hbMem_eq0, hbMem_eqnz := hbMem_eqnz,
    hcu_mem := hcu_mem, hseq_mem := hseq_mem, hlse_load := hlse_load
  }

theorem eval_o_view_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding) {oW : Width}
    (hoW : cfg.oFmt.regWidth? = some oW)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.outputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv) (xs : List ℤ),
        xs = [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv),
        e.toInts = [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 120 .w64 +
            (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
             (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
             (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (d_f : ℤ)) * (oW.bytes : ℤ))
            (.float cfg.oFmt))) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b i_f h_f d_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, i_f.isLt, h_f.isLt, d_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, ei, eh, ed, ⟨⟩⟩ b i_f h_f d_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.1); subst hi'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.2.1); subst hh'
    have hd' : ed = d_f := Fin.ext (Int.ofNat.inj he.2.2.2); subst hd'
    have hbm := F.hbMem_b eb; have hcu := F.hcu_mem eb
    have hge0_cu : 0 ≤ paramInt L 200 .w64 + bMemOf L M₀ eb * 4 := by have := F.hp200_b.1; omega
    have hcs_sb : signedBits .w32 (cuStartOf L M₀ eb) = cuStartOf L M₀ eb := signedBits_w32_of_lt (by omega)
    have hbm_sb : signedBits .w32 (bMemOf L M₀ eb) = bMemOf L M₀ eb := signedBits_w32_of_lt (by have := F.hB_lt; omega)
    by_cases h224 : paramInt L 224 .w64 = 0
    · have hbm0 := F.hbMem_eq0 eb h224
      rw [hbm0] at hge0_cu hcu
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        get0_ts, get2_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge0_cu, F.hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrO, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_stO0, cfg.hp_stO2,
        F.hint_120, F.hint_128, F.hint_136, F.hint_200, F.hint_224, hcu.2.1, hcs_sb, SrcType.ptxWidth, hoW]
    · have hge_vb : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
      have hint_vb := (F.hbMem_eqnz eb h224).2
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        get0_ts, get2_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge_vb, not_lt.mpr hge0_cu, F.hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrO, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_stO0, cfg.hp_stO2,
        F.hint_120, F.hint_128, F.hint_136, F.hint_200, F.hint_224, hint_vb, hbm_sb, hcu.2.1, hcs_sb,
        SrcType.ptxWidth, hoW]

theorem eval_lse_view_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.outputs[1]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (xs : List ℤ),
        xs = [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
        e.toInts = [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 152 .w64 +
            (cuStartOf L M₀ b + (i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4)
            (.float .fp32))) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b h_f i_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, h_f.isLt, i_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, eh, ei, ⟨⟩⟩ b h_f i_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.1); subst hh'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.2); subst hi'
    have hbm := F.hbMem_b eb; have hcu := F.hcu_mem eb
    have hge0_cu : 0 ≤ paramInt L 200 .w64 + bMemOf L M₀ eb * 4 := by have := F.hp200_b.1; omega
    have hcs_sb : signedBits .w32 (cuStartOf L M₀ eb) = cuStartOf L M₀ eb := signedBits_w32_of_lt (by omega)
    have hbm_sb : signedBits .w32 (bMemOf L M₀ eb) = bMemOf L M₀ eb := signedBits_w32_of_lt (by have := F.hB_lt; omega)
    by_cases h224 : paramInt L 224 .w64 = 0
    · have hbm0 := F.hbMem_eq0 eb h224
      rw [hbm0] at hge0_cu hcu
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        get1_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge0_cu, F.hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrLSE, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_stLSE1,
        F.hint_152, F.hint_160, F.hint_200, F.hint_224, hcu.2.1, hcs_sb]
    · have hge_vb : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
      have hint_vb := (F.hbMem_eqnz eb h224).2
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        get1_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge_vb, not_lt.mpr hge0_cu, F.hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrLSE, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_vbPtr_none, cfg.hp_stLSE1,
        F.hint_152, F.hint_160, F.hint_200, F.hint_224, hint_vb, hbm_sb, hcu.2.1, hcs_sb]

theorem eval_oaccum_view_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.inputs[0]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (d_f : Fin Dv) (xs : List ℤ),
        xs = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (d_f : Fin Dv),
        e.toInts = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 8 .w64 +
            ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
             cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
             (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
             (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) + (d_f : ℤ)) * 4) (.float .fp32)) ∧
        ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b s_f h_f i_f d_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, s_f.isLt, h_f.isLt, i_f.isLt, d_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, es, eh, ei, ed, ⟨⟩⟩ b s_f h_f i_f d_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hs' : es = s_f := Fin.ext (Int.ofNat.inj he.2.1); subst hs'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.2.1); subst hh'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.2.2.1); subst hi'
    have hd' : ed = d_f := Fin.ext (Int.ofNat.inj he.2.2.2.2); subst hd'
    have hbm := F.hbMem_b eb; have hcu := F.hcu_mem eb
    have hge0_cu : 0 ≤ paramInt L 200 .w64 + bMemOf L M₀ eb * 4 := by have := F.hp200_b.1; omega
    have hcs_sb : signedBits .w32 (cuStartOf L M₀ eb) = cuStartOf L M₀ eb := signedBits_w32_of_lt (by omega)
    have hbm_sb : signedBits .w32 (bMemOf L M₀ eb) = bMemOf L M₀ eb := signedBits_w32_of_lt (by have := F.hB_lt; omega)
    constructor
    · by_cases h224 : paramInt L 224 .w64 = 0
      · have hbm0 := F.hbMem_eq0 eb h224
        rw [hbm0] at hge0_cu hcu
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
          get0_ts, get2_ts, get3_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge0_cu, F.hp200_ne0, h224,
          cfg.hVarlen, cfg.hp_ptrOP, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr,
          cfg.hp_stOP0, cfg.hp_stOP2, cfg.hp_stOP3,
          F.hint_8, F.hint_40, F.hint_48, F.hint_56, F.hint_200, F.hint_224, hcu.2.1, hcs_sb]
      · have hge_vb : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
        have hint_vb := (F.hbMem_eqnz eb h224).2
        dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
          get0_ts, get2_ts, get3_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
          not_lt.mpr hge_vb, not_lt.mpr hge0_cu, F.hp200_ne0, h224,
          cfg.hVarlen, cfg.hp_ptrOP, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_vbPtr_none,
          cfg.hp_stOP0, cfg.hp_stOP2, cfg.hp_stOP3,
          F.hint_8, F.hint_40, F.hint_48, F.hint_56, F.hint_200, F.hint_224, hint_vb, hbm_sb, hcu.2.1, hcs_sb]
    · exact ⟨((i_in.oaccum eb es eh ei ed : 𝕜) : ExtReal 𝕜), by lowered_simp []⟩

theorem eval_lseaccum_view_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout) :
    ∃ view, layout.inputs[1]? = some view ∧
      ∃ (f_layout : view.shape.Tensor Layout.Expr), view.f_layout = some f_layout ∧
      (∀ (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) (xs : List ℤ),
        xs = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] → view.shape.InShape xs) ∧
      (∀ (e : Spec.Shape.Index view.shape) (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)),
        e.toInts = [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] →
        eval binding params L M₀ (view.var[e] + f_layout[e]) =
          some (.pointer (paramInt L 72 .w64 +
            ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
             (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
             (i_f : ℤ) + cuStartOf L M₀ b) * 4) (.float .fp32))) := by
  dsimp only [FlashAttnFwdCombine_spec] at hlay
  injection hlay with hlay; subst hlay
  refine ⟨_, rfl, _, rfl, ?_, ?_⟩
  · intro b s_f h_f i_f xs hxs; subst hxs
    simp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.InShape,
      Int.natCast_nonneg, Nat.cast_lt, b.isLt, s_f.isLt, h_f.isLt, i_f.isLt,
      Int.toNat_natCast, exists_prop, and_self, true_and]
  · rintro ⟨eb, es, eh, ei, ⟨⟩⟩ b s_f h_f i_f he
    dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
      Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar, Spec.Shape.Index.toInts] at he
    simp only [List.cons.injEq, and_true] at he
    have hb' : eb = b := Fin.ext (Int.ofNat.inj he.1); subst hb'
    have hs' : es = s_f := Fin.ext (Int.ofNat.inj he.2.1); subst hs'
    have hh' : eh = h_f := Fin.ext (Int.ofNat.inj he.2.2.1); subst hh'
    have hi' : ei = i_f := Fin.ext (Int.ofNat.inj he.2.2.2); subst hi'
    have hbm := F.hbMem_b eb; have hcu := F.hcu_mem eb
    have hge0_cu : 0 ≤ paramInt L 200 .w64 + bMemOf L M₀ eb * 4 := by have := F.hp200_b.1; omega
    have hcs_sb : signedBits .w32 (cuStartOf L M₀ eb) = cuStartOf L M₀ eb := signedBits_w32_of_lt (by omega)
    have hbm_sb : signedBits .w32 (bMemOf L M₀ eb) = bMemOf L M₀ eb := signedBits_w32_of_lt (by have := F.hB_lt; omega)
    by_cases h224 : paramInt L 224 .w64 = 0
    · have hbm0 := F.hbMem_eq0 eb h224
      rw [hbm0] at hge0_cu hcu
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        get1_ts, get2_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge0_cu, F.hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_stLP1, cfg.hp_stLP2,
        F.hint_72, F.hint_96, F.hint_104, F.hint_200, F.hint_224, hcu.2.1, hcs_sb]
    · have hge_vb : 0 ≤ paramInt L 224 .w64 + (eb : ℤ) * 4 := by have := F.hp224_b.1; omega
      have hint_vb := (F.hbMem_eqnz eb h224).2
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance]
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, cfg.hparams,
        get1_ts, get2_ts, String.reduceAppend, Option.isSome_some, beq_self_eq_true, Bool.false_eq_true,
        not_lt.mpr hge_vb, not_lt.mpr hge0_cu, F.hp200_ne0, h224,
        cfg.hVarlen, cfg.hp_ptrLP, cfg.hp_cu, cfg.hp_cu_none, cfg.hp_vbPtr, cfg.hp_vbPtr_none,
        cfg.hp_stLP1, cfg.hp_stLP2, F.hint_72, F.hint_96, F.hint_104, F.hint_200, F.hint_224,
        hint_vb, hbm_sb, hcu.2.1, hcs_sb]

theorem eval_lseaccum_load_bounds_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    (hmem : ViewsInMemory (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits) params binding L M₀)
    (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b)) :
    let p : ℤ := paramInt L 72 .w64 +
      ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
       (i_f : ℤ) + cuStartOf L M₀ b) * 4
    0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M₀.load p.toNat .w32 = some (.num .fp32 x) := by
  obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view_vl cfg F (layout := _) rfl
  obtain ⟨e, he_eq⟩ := (hinSh b s_f h_f i_f _ rfl).exists_toInts
  have hinm := (hmem _ rfl).1 view (List.mem_of_getElem? hv1)
  obtain ⟨h0, h1⟩ := hinm f_layout hfl e _ (.float .fp32) .w32 (heval_e e b s_f h_f i_f he_eq) rfl
  obtain ⟨_, x, hx⟩ := F.hlse_load b s_f h_f i_f
  exact ⟨h0, by simp [Width.bytes] at h1; omega, x, hx⟩

theorem finish_lse_write_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {w : WriteEventSummary}
    (hview : w.elem.view = 1) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b))
    (haddr : evalIntRV rv env M₀ w.addr =
      some ((paramInt L 152 .w64 +
        (cuStartOf L M₀ b + (i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64))
    (hidx : w.elem.indicesAtRV rv env M₀ = some [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]) :
    ∃ view, layout.outputs[w.elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, w.elem.indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ w.addr = some start ∧ 0 < w.span ∧
        (widthOfBytes w.bytes).isSome ∧
        ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧
          ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
            ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
         (view.hasBuffer binding params L ∧
          ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
            ∃ p w_t, view.BufferCell params binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
              ∀ (k' : ℕ) (o : TensorLayout (Outcome (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
                (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit)), layout.outputs[k']? = some o →
                ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
                  p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lse_view_vl cfg F hlay
  refine ⟨view, by rw [hview]; exact hv1, f_layout, hfl, _, hidx, _, haddr,
    by omega, by rw [hbytes]; decide, Or.inl ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have hbump : bumpLast [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] 0 = [(b : ℤ), (h_f : ℤ), (i_f : ℤ)] := by
    simp [bumpLast]
  refine ⟨hbump ▸ hinSh b h_f i_f _ rfl, fun e he => ?_⟩
  rw [hbump] at he
  refine ⟨_, .float .fp32, .w32, heval_e e b h_f i_f he, rfl, by rw [hspan, hbytes]; decide, ?_, Or.inl hspan⟩
  simp only [Width.bytes]; congr 1; ring

theorem finish_o_write_f16_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    (hoW : cfg.oFmt.regWidth? = some .w16)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {w : WriteEventSummary}
    (hview : w.elem.view = 0) (hbytes : w.bytes = 4) (hspan : w.span = 2)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) {col : ℤ}
    (hcol2 : 2 ∣ col) (hcol0 : 0 ≤ col) (hcol1 : col + 1 < (Dv : ℤ))
    (haddr : evalIntRV rv env M₀ w.addr =
      some ((paramInt L 120 .w64 +
        (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
         (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) + col) * 2) % 2 ^ 64))
    (hidx : w.elem.indicesAtRV rv env M₀ = some [(b : ℤ), (i_f : ℤ), (h_f : ℤ), col]) :
    ∃ view, layout.outputs[w.elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, w.elem.indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ w.addr = some start ∧ 0 < w.span ∧
        (widthOfBytes w.bytes).isSome ∧
        ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧
          ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
            ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
         (view.hasBuffer binding params L ∧
          ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
            ∃ p w_t, view.BufferCell params binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
              ∀ (k' : ℕ) (o : TensorLayout (Outcome (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
                (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit)), layout.outputs[k']? = some o →
                ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
                  p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_o_view_vl cfg (oW := .w16) hoW F hlay
  refine ⟨view, by rw [hview]; exact hv0, f_layout, hfl, _, hidx, _, haddr,
    by omega, by rw [hbytes]; decide, Or.inl ?_⟩
  intro k hk
  let d_f : Fin Dv := ⟨(col + k).toNat, by omega⟩
  have hdf : (d_f : ℤ) = col + k := by dsimp only [d_f]; omega
  have hbump : bumpLast [(b : ℤ), (i_f : ℤ), (h_f : ℤ), col] k =
      [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] := by
    simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, hdf]
  refine ⟨hbump ▸ hinSh b i_f h_f d_f _ rfl, fun e he => ?_⟩
  rw [hbump] at he
  refine ⟨_, .float cfg.oFmt, .w16, heval_e e b i_f h_f d_f he, hoW, by rw [hspan, hbytes]; decide, ?_, Or.inr ?_⟩
  · simp only [Width.bytes, hdf]; congr 1; ring
  · rw [hbytes]; simp only [Width.bytes, hdf]
    obtain ⟨m0, hm0⟩ := F.hsO0_al
    obtain ⟨m2, hm2⟩ := F.hsO2_al
    obtain ⟨mc, hmc⟩ := hcol2
    have h120 : 4 ∣ paramInt L 120 .w64 := by have := F.hp120_al; omega
    obtain ⟨mp, hmp⟩ := h120
    have hdvd : (4 : ℤ) ∣ (paramInt L 120 .w64 +
        (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
         (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (col + k)) * 2 - k * 2) := by
      refine ⟨mp + (cuStartOf L M₀ b + (i_f : ℤ)) * (2 * m0) + (h_f : ℤ) * (2 * m2) + mc, ?_⟩
      rw [hmp, hm0, hm2, hmc]; ring
    exact Int.emod_eq_zero_of_dvd hdvd

theorem finish_o_write_fp32_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    (hoW : cfg.oFmt.regWidth? = some .w32)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {w : WriteEventSummary}
    (hview : w.elem.view = 0) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv)
    (haddr : evalIntRV rv env M₀ w.addr =
      some ((paramInt L 120 .w64 +
        (cuStartOf L M₀ b * signedBits .w64 (paramInt L 128 .w64) +
         (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (d_f : ℤ)) * 4) % 2 ^ 64))
    (hidx : w.elem.indicesAtRV rv env M₀ = some [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]) :
    ∃ view, layout.outputs[w.elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, w.elem.indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ w.addr = some start ∧ 0 < w.span ∧
        (widthOfBytes w.bytes).isSome ∧
        ((∀ k < w.span, view.shape.InShape (bumpLast idx k) ∧
          ∀ e : view.shape.Index, e.toInts = bumpLast idx k →
            ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0)) ∨
         (view.hasBuffer binding params L ∧
          ∀ k < w.span, ¬ view.shape.InShape (bumpLast idx k) ∧
            ∃ p w_t, view.BufferCell params binding L p w_t ∧ w.span * w_t.bytes = w.bytes ∧
              start = (p - k * w_t.bytes) % 2 ^ 64 ∧
              (w.span = 1 ∨ (p - k * w_t.bytes) % w.bytes = 0) ∧
              ∀ (k' : ℕ) (o : TensorLayout (Outcome (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
                (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit)), layout.outputs[k']? = some o →
                ∀ (e : o.shape.Index) (q : ℤ) (wo : Width), o.CellAt params binding L M₀ e q wo →
                  p + w_t.bytes ≤ q ∨ q + wo.bytes ≤ p)) := by
  obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_o_view_vl cfg (oW := .w32) hoW F hlay
  refine ⟨view, by rw [hview]; exact hv0, f_layout, hfl, _, hidx, _, haddr,
    by omega, by rw [hbytes]; decide, Or.inl ?_⟩
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have hbump : bumpLast [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] 0 =
      [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] := by simp [bumpLast]
  refine ⟨hbump ▸ hinSh b i_f h_f d_f _ rfl, fun e he => ?_⟩
  rw [hbump] at he
  refine ⟨_, .float cfg.oFmt, .w32, heval_e e b i_f h_f d_f he, hoW, by rw [hspan, hbytes]; decide, ?_, Or.inl hspan⟩
  simp only [Width.bytes]; congr 1; ring

theorem finish_lseaccum_read_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {r : ReadEventSummary} {elem : ViewElem}
    (hview : elem.view = 1) (hbytes : r.bytes = 4)
    (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b))
    (haddr : evalIntRV rv env M₀ r.addr =
      some ((paramInt L 72 .w64 +
        ((s_f : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 104 .w64) +
         (i_f : ℤ) + cuStartOf L M₀ b) * 4) % 2 ^ 64))
    (hidx : elem.indicesAtRV rv env M₀ = some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)]) :
    ∃ view, layout.inputs[elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, elem.indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ r.addr = some start ∧ 0 < 1 ∧
        ∀ (j : ℕ), j < 1 → ((view.hasBuffer binding params L ∧
            ∃ p w_t, view.BufferCell params binding L p w_t ∧ 1 * w_t.bytes = r.bytes ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧
          ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
            ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ 1 * w_t.bytes = r.bytes ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
              (1 = 1 ∨ (p - j * w_t.bytes) % r.bytes = 0 ∧ (∃ f, target = .float f) ∧
                ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view_vl cfg F hlay
  refine ⟨view, by rw [hview]; exact hv1, f_layout, hfl, _, hidx, _, haddr, by omega, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hbump : bumpLast [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] 0 =
      [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ)] := by simp [bumpLast]
  refine ⟨Or.inr (hbump ▸ hinSh b s_f h_f i_f _ rfl), fun e he => ?_⟩
  rw [hbump] at he
  refine ⟨_, .float .fp32, .w32, heval_e e b s_f h_f i_f he, rfl, by rw [hbytes]; decide, ?_, Or.inl rfl⟩
  simp only [Width.bytes]; congr 1; ring

theorem finish_oaccum_read_vl {params : List Param} {binding : Binding}
    (cfg : VarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsVL cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {r : ReadEventSummary} {elem : ViewElem}
    (hview : elem.view = 0) (hbytes : r.bytes = 16)
    (b : Fin B) (s_f : Fin (numSplits b)) (h_f : Fin H) (i_f : Fin (seqlen_q b))
    {col : ℤ} (hcol4 : 4 ∣ col) (hcol0 : 0 ≤ col) (hcol3 : col + 3 < (Dv : ℤ))
    (haddr : evalIntRV rv env M₀ r.addr =
      some ((paramInt L 8 .w64 +
        ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
         cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
         (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) + col) * 4) % 2 ^ 64))
    (hidx : elem.indicesAtRV rv env M₀ = some [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), col]) :
    ∃ view, layout.inputs[elem.view]? = some view ∧
      ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, elem.indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ r.addr = some start ∧ 0 < 4 ∧
        ∀ (j : ℕ), j < 4 → ((view.hasBuffer binding params L ∧
            ∃ p w_t, view.BufferCell params binding L p w_t ∧ 4 * w_t.bytes = r.bytes ∧
              start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧
          ∀ e : view.shape.Index, e.toInts = bumpLast idx j →
            ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
              target.ptxWidth = some w_t ∧ 4 * w_t.bytes = r.bytes ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
              (4 = 1 ∨ (p - j * w_t.bytes) % r.bytes = 0 ∧ (∃ f, target = .float f) ∧
                ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ :=
    eval_oaccum_view_vl cfg (s_st := s_st) (i_in := i_in) F hlay
  refine ⟨view, by rw [hview]; exact hv0, f_layout, hfl, _, hidx, _, haddr, by omega, ?_⟩
  intro j hj
  let d_f : Fin Dv := ⟨(col + j).toNat, by omega⟩
  have hdf : (d_f : ℤ) = col + j := by dsimp only [d_f]; omega
  have hbump : bumpLast [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), col] j =
      [(b : ℤ), (s_f : ℤ), (h_f : ℤ), (i_f : ℤ), (d_f : ℤ)] := by
    simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, hdf]
  refine ⟨Or.inr (hbump ▸ hinSh b s_f h_f i_f d_f _ rfl), fun e he => ?_⟩
  rw [hbump] at he
  obtain ⟨hev_p, hex_r⟩ := heval_e e b s_f h_f i_f d_f he
  refine ⟨_, .float .fp32, .w32, hev_p, rfl, by rw [hbytes]; decide, ?_, Or.inr ⟨?_, ⟨.fp32, rfl⟩, hex_r⟩⟩
  · simp only [Width.bytes, hdf]; congr 1; ring
  · rw [hbytes]; simp only [Width.bytes, hdf]
    obtain ⟨m0, hm0⟩ := F.hsOP0_al
    obtain ⟨m2, hm2⟩ := F.hsOP2_al
    obtain ⟨m3, hm3⟩ := F.hsOP3_al
    obtain ⟨mc, hmc⟩ := hcol4
    have h8 : 16 ∣ paramInt L 8 .w64 := Int.dvd_of_emod_eq_zero F.hp8_al
    obtain ⟨mp, hmp⟩ := h8
    have hdvd : (16 : ℤ) ∣ (paramInt L 8 .w64 +
        ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
         cuStartOf L M₀ b * signedBits .w64 (paramInt L 40 .w64) +
         (i_f : ℤ) * signedBits .w64 (paramInt L 40 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 56 .w64) + (col + j)) * 4 - j * 4) := by
      refine ⟨mp + (s_f : ℤ) * m2 + (cuStartOf L M₀ b + (i_f : ℤ)) * m0 + (h_f : ℤ) * m3 + mc, ?_⟩
      rw [hmp, hm0, hm2, hm3, hmc]; ring
    exact Int.emod_eq_zero_of_dvd hdvd

end FA_3.FlashAttnFwdCombine.VarlenBase
