import DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Internal.DLF.Summary
import DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Internal.Structural.Structural
import Reconstruct.DlfDrf.Mqa2LoopModel
import Reconstruct.DlfDrf.PipeDlf

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `HB`, zero `DRF`, zero SMT,
zero `sorryAx`, zero `native_decide`) Deadlock-Freedom & Termination certificate for DeepGEMM
`sm90_fp8_mqa_logits` (`eaf9e9d8fe`).

Proves `summary.AllCtasDeadlockFreeRV memSpec params binding SafeMqaDlfRun` over the exact
`RunVal`-evaluated PTX synchronization program `summary.syncModelRV L cid M₀ rv` (with faithful
32-lane full-warp collective barriers and exact 2-loop parameterized KV pipeline) by:
1. Extracting all precondition bounds directly from `(memSpec.pre L M₀)` and
   `LoweredSpec.of (memSpec.spec sz)`: `MqaLogitsIn.Valid`, the spec's `holds` bound
   `((Sq + 1)/2 + 131)/132 * ((Skv + 255)/256) < 2^32`, `cu_seq_len_k_start`/`end` loads,
   and all 4 TMA descriptor byte counts (`16384, 32768, 1024, 512`) via `tmapBytes_of_descsLaid`.
2. Proving both 32-bit `carriedFolds` (`site 422, r1948` and `site 118, r1952`) and the WGMMA
   reduction `t107` evaluate exactly to `prefixSum K i < 2^32`.
3. Matching `evalItemsExtRV` for all 7 thread groups (`0..511` math warps, `512` TMA leader with
   4× unrolled KV loop + 0..3 remainder via `Mqa2Loop.flatMap_range_div4_mod4`, `513..543` TMA0
   followers, `544..639` idle TMA warps) to `Mqa2Loop.allThreadsR N K slots`.
4. Transporting all six `SyncModel` conditions from `mqa2Model_conditions` onto `summary.syncModelRV`
   via `syncModel_conditions_transport_prog`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1600000
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert PtxSem.Symbolic.Reconstruct.DlfDrf
open PtxSem.Symbolic.Reconstruct.DlfDrf.Mqa2Loop
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm90_fp8_mqa_logits
open _ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4_
open DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Structural (SafeMqaLaunch)

namespace DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.DLF

section Certificate

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-! ## 1. Safe Domain & Precondition Extraction -/

/-- Exact DLF safe run predicate: standard host launch contract `(memSpec.pre L M₀)` plus
`SafeMqaLaunch sz` (`sz.Skv % 4 = 0 ∧ sz.Sq * 64 < 2^31 ∧ sz.Skv < 2^31`). -/
def SafeMqaDlfRun (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (_i : (memSpec (𝕜 := 𝕜)).In sz) (_rv : RunVal 𝕜) : Prop :=
  (memSpec (𝕜 := 𝕜)).pre L M₀ ∧ SafeMqaLaunch sz

private def pBase (L : Launch 𝕜) (off : Addr) : Nat := (paramInt L off .w64).toNat

structure DlfPreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes)
    (i : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv) : Prop where
  hValid : MqaLogitsIn.Valid sz.L i
  hTotal : ((sz.Sq + 1) / 2 + 131) / 132 * ((sz.Skv + 255) / 256) < 4294967296
  hgx : L.nctaid.x = 132
  hgy : L.nctaid.y = 1
  hgz : L.nctaid.z = 1
  hload0 : L.param.load 0 .w32 = some (.int (sz.Sq : ℤ))
  hload4 : L.param.load 4 .w32 = some (.int (sz.Skv : ℤ))
  hload16 : 0 < sz.Sq → L.param.load 16 .w64 = some (.int (pBase L 16 : ℤ))
  hload24 : 0 < sz.Sq → L.param.load 24 .w64 = some (.int (pBase L 24 : ℤ))
  hb16_lt : 0 < sz.Sq → pBase L 16 < 2 ^ 64
  hb24_lt : 0 < sz.Sq → pBase L 24 < 2 ^ 64
  hks : ∀ r : Fin sz.Sq,
    pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
    M₀.load (pBase L 16 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_start r : ℤ))
  hke : ∀ r : Fin sz.Sq,
    pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
    M₀.load (pBase L 24 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_end r : ℤ))
  htmap64 : ∃ m, L.tmaps 64 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 16384
  htmap192 : ∃ m, L.tmaps 192 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 32768
  htmap320 : ∃ m, L.tmaps 320 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 1024
  htmap448 : ∃ m, L.tmaps 448 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 512

private theorem summary_params :
    summary.params = [(0, Width.w32), (16, Width.w64), (24, Width.w64), (4, Width.w32), (32, Width.w64), (8, Width.w32)] := rfl

private theorem hb_tmap_q :
    binding "tensor_map_q" = some (.tensorMap
      "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_6"
      0 .base (.pointer (.float .e4m3fn))) := rfl
private theorem hb_tmap_kv :
    binding "tensor_map_kv" = some (.tensorMap
      "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_7"
      0 .base (.pointer (.float .e4m3fn))) := rfl
private theorem hb_tmap_kvs :
    binding "tensor_map_kv_scales" = some (.tensorMap
      "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_8"
      0 .base (.pointer (.float .fp32))) := rfl
private theorem hb_tmap_w :
    binding "tensor_map_weights" = some (.tensorMap
      "_ZN9deep_gemm19sm90_fp8_mqa_logitsILj64ELj128ELj2ELj256ELj3ELj3ELj132ELj128ELj512EfEEvjjjPjS1_PT8_14CUtensorMap_stS4_S4_S4__param_9"
      0 .base (.pointer (.float .fp32))) := rfl

private theorem load_of_intAt_eq {m : Mem 𝕜} {a : Addr} {w : Width} {z : ℤ}
    (h : MemRead.intAt? m a w = some z) : m.load a w = some (.int z) := by
  unfold MemRead.intAt? at h
  cases hl : m.load a w with
  | none => simp [hl] at h
  | some v =>
    cases v with
    | int z' => simp [hl] at h; rw [h]
    | num _ | pair _ _ => simp [hl] at h

private theorem tmapBytes_of_descsLaid {L : Launch 𝕜}
    (hDescs : DescsLaid params binding tensorDescs L)
    {name : String} {desc : TensorDesc} (hmemD : (name, desc) ∈ tensorDescs)
    {pname : String} {off : Nat} {target : SrcType}
    (hb : binding name = some (.tensorMap pname off .base (.pointer target)))
    {p : Param} (hp : p ∈ params) (hpn : p.name = pname)
    {w : Width} (hw : target.ptxWidth = some w) :
    ∃ m, L.tmaps (p.offset + off) = some m ∧
      ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) =
        ((desc.box.foldl (· * ·) 1 * w.bytes : ℕ) : ℤ) := by
  have hspec := hDescs (name, desc) hmemD
  rw [hb] at hspec
  obtain ⟨m, hm, helem, hbox, _⟩ := hspec pname off target rfl p hp hpn
  rw [hw] at helem
  have hwEq : w = m.elem := Option.some.inj helem
  exact ⟨m, hm, by rw [hbox, hwEq]⟩

theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    DlfPreFacts L M₀ sz i := by
  have hParamFit : MemIntFits L.param := hL.2.2.2.2.2
  have hpre_orig := hpre
  dsimp only [memSpec, MemSpec.of] at s i hSp
  rcases sz with ⟨Sq, H, D, Skv, L_s⟩
  obtain ⟨_, _, _, hDescs, _, hall⟩ := hSp
  have ⟨hmem, _, _, _, _, _, _⟩ := hall { Sq, H, D, Skv, L := L_s } s i hpre_orig
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm90_fp8_mqa_logits_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨⟨⟨hValid, _, _⟩, _, _, _⟩, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨_, _, _, _, _, hks_in, hke_in, _, hSq_in, hSkv_in, _, _, _, _, hTot_in, hGrid_in, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hGrid_in
  have hgx : L.nctaid.x = 132 := by omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = 1 := by omega
  have hint0 : MemRead.intAt? L.param 0 .w32 = some (Sq : ℤ) := by
    have h := hSq_in PUnit.unit
    cases h0 : MemRead.intAt? L.param 0 .w32 with
    | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h0] at h
    | some z =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h0] at h
      exact congrArg some h
  have hld0 : L.param.load 0 .w32 = some (.int (Sq : ℤ)) := load_of_intAt_eq hint0
  have hint4 : MemRead.intAt? L.param 4 .w32 = some (Skv : ℤ) := by
    have h := hSkv_in PUnit.unit
    cases h4 : MemRead.intAt? L.param 4 .w32 with
    | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h4] at h
    | some z =>
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h4] at h
      exact congrArg some h
  have hld4 : L.param.load 4 .w32 = some (.int (Skv : ℤ)) := load_of_intAt_eq hint4
  have hTot : ((Sq + 1) / 2 + 131) / 132 * ((Skv + 255) / 256) < 4294967296 := by
    have h := hTot_in PUnit.unit
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0, hint4] at h
    have ht1 : ((Sq : ℤ) + 2 - 1).tdiv 2 = (((Sq + 1) / 2 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have ht2 : ((((Sq + 1) / 2 : ℕ) : ℤ) + 132 - 1).tdiv 132 = ((((Sq + 1) / 2 + 131) / 132 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have ht3 : ((Skv : ℤ) + 256 - 1).tdiv 256 = (((Skv + 255) / 256 : ℕ) : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [ht1, ht2, ht3] at h
    exact_mod_cast h
  have h16_all : 0 < Sq →
      MemRead.intAt? L.param 16 .w64 = some (pBase L 16 : ℤ) ∧
      L.param.load 16 .w64 = some (.int (pBase L 16 : ℤ)) ∧
      pBase L 16 < 2 ^ 64 := by
    intro hSq
    have hc := hks_in ⟨⟨0, hSq⟩, ()⟩
    cases h16 : MemRead.intAt? L.param 16 .w64 with
    | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h16] at hc
    | some z16 =>
      have hld := load_of_intAt_eq h16
      have hfit := hParamFit 16 .w64 z16 hld
      simp only [Width.bits] at hfit
      have hp : (pBase L 16 : ℤ) = z16 := by
        unfold pBase paramInt; simp [h16]; omega
      rw [hp]
      exact ⟨rfl, hld, by omega⟩
  have h24_all : 0 < Sq →
      MemRead.intAt? L.param 24 .w64 = some (pBase L 24 : ℤ) ∧
      L.param.load 24 .w64 = some (.int (pBase L 24 : ℤ)) ∧
      pBase L 24 < 2 ^ 64 := by
    intro hSq
    have hc := hke_in ⟨⟨0, hSq⟩, ()⟩
    cases h24 : MemRead.intAt? L.param 24 .w64 with
    | none => lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, h24] at hc
    | some z24 =>
      have hld := load_of_intAt_eq h24
      have hfit := hParamFit 24 .w64 z24 hld
      simp only [Width.bits] at hfit
      have hp : (pBase L 24 : ℤ) = z24 := by
        unfold pBase paramInt; simp [h24]; omega
      rw [hp]
      exact ⟨rfl, hld, by omega⟩
  have hks : ∀ r : Fin Sq,
      pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
      M₀.load (pBase L 16 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_start r : ℤ)) := by
    intro r
    have hSq : 0 < Sq := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    obtain ⟨hint16, _, _⟩ := h16_all hSq
    have hv := hks_in ⟨r, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.1 _ rfl ⟨r, ⟨⟩⟩ (pBase L 16 + (r.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint16]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 16 + (r.val : ℤ) * 4).toNat = pBase L 16 + r.val * 4 := by omega
    have h_bound : pBase L 16 + r.val * 4 + 4 ≤ 2 ^ 64 := by omega
    refine ⟨h_bound, ?_⟩
    cases hld : M₀.load (pBase L 16 + r.val * 4) .w32 with
    | none => rw [h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ => rw [h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.cu_seq_len_k_start r : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have hke : ∀ r : Fin Sq,
      pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 ∧
      M₀.load (pBase L 24 + r.val * 4) .w32 = some (.int (i.cu_seq_len_k_end r : ℤ)) := by
    intro r
    have hSq : 0 < Sq := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
    obtain ⟨hint24, _, _⟩ := h24_all hSq
    have hv := hke_in ⟨r, ⟨⟩⟩
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
      Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint24] at hv
    have hm := (hmem _ rfl).1
    dsimp only [sm90_fp8_mqa_logits_spec] at hm
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hm
    have hmr := hm.2.2.2.2.2.2.1 _ rfl ⟨r, ⟨⟩⟩ (pBase L 24 + (r.val : ℤ) * 4) (.int .w32 false) .w32 (by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
        Spec.TensorLayout.of, Spec.Shape.at, Option.isSome_some, hint24]) rfl
    simp only [Width.bytes] at hmr
    obtain ⟨h_lo, h_hi⟩ := hmr
    have h_addr : (pBase L 24 + (r.val : ℤ) * 4).toNat = pBase L 24 + r.val * 4 := by omega
    have h_bound : pBase L 24 + r.val * 4 + 4 ≤ 2 ^ 64 := by omega
    refine ⟨h_bound, ?_⟩
    cases hld : M₀.load (pBase L 24 + r.val * 4) .w32 with
    | none => rw [h_addr] at hv; simp [MemRead.intAt?, hld] at hv
    | some val =>
      cases val with
      | num _ | pair _ _ => rw [h_addr] at hv; simp [MemRead.intAt?, hld] at hv
      | int z =>
        rw [h_addr] at hv
        simp only [MemRead.intAt?, hld, Option.bind_some, SrcValue.Same, Option.map_some,
          Option.some.injEq, SrcValue.int.injEq] at hv
        have hz_eq : z = (i.cu_seq_len_k_end r : ℤ) := by
          rcases hv with ⟨_, h1⟩ | ⟨_, _, hne, _⟩
          · exact h1
          · cases hne
        rw [hz_eq]
  have htmap64 : ∃ m, L.tmaps 64 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 16384 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_q") (desc := { box := [128, 128], swizzle := 128, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_q (p := params[6]'(by decide)) (List.getElem_mem _) rfl (w := .w8) rfl
  have htmap192 : ∃ m, L.tmaps 192 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 32768 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_kv") (desc := { box := [128, 256], swizzle := 128, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_kv (p := params[7]'(by decide)) (List.getElem_mem _) rfl (w := .w8) rfl
  have htmap320 : ∃ m, L.tmaps 320 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 1024 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_kv_scales") (desc := { box := [256, 1], swizzle := 0, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_kvs (p := params[8]'(by decide)) (List.getElem_mem _) rfl (w := .w32) rfl
  have htmap448 : ∃ m, L.tmaps 448 = some m ∧ ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = 512 := by
    simpa [params, Width.bytes] using tmapBytes_of_descsLaid hDescs
      (name := "tensor_map_weights") (desc := { box := [64, 2], swizzle := 0, dims := [], strides := [] })
      (by simp [tensorDescs]) hb_tmap_w (p := params[9]'(by decide)) (List.getElem_mem _) rfl (w := .w32) rfl
  exact ⟨hValid, hTot, hgx, hgy, hgz, hld0, hld4,
    fun h => (h16_all h).2.1, fun h => (h24_all h).2.1,
    fun h => (h16_all h).2.2, fun h => (h24_all h).2.2,
    hks, hke, htmap64, htmap192, htmap320, htmap448⟩

/-! ## 2. Concrete `(N, K, slots)` for CTA `cidX` -/

/-- Outer Q-block loop trip count for CTA `cidX`. -/
def mqaN (Sq cidX : Nat) : Nat :=
  if cidX < (Sq + 1) / 2 then ((Sq + 1) / 2 - cidX + 131) / 132 else 0

/-- Helper lookup into `cu_seq_len_k_start` / `cu_seq_len_k_end` clamped to `Sq - 1`. -/
def mqaKsOf {sz : Sizes} (inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv) (r : Nat) : Nat :=
  if h : 0 < sz.Sq then
    inp.cu_seq_len_k_start ⟨min r (sz.Sq - 1), by omega⟩
  else 0

def mqaKeOf {sz : Sizes} (inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv) (r : Nat) : Nat :=
  if h : 0 < sz.Sq then
    inp.cu_seq_len_k_end ⟨min r (sz.Sq - 1), by omega⟩
  else 0

/-- Inner KV-block loop trip count `K(i)` at outer iteration `i` for CTA `cidX`. -/
def mqaK {sz : Sizes} (inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv) (cidX i : Nat) : Nat :=
  let q0 := 2 * (cidX + i * 132)
  let ks := min (min (mqaKsOf inp q0) sz.Skv) (mqaKsOf inp (q0 + 1))
  let ke := max (min (mqaKeOf inp q0) sz.Skv) (min (mqaKeOf inp (q0 + 1)) sz.Skv)
  (255 + ke - ks / 4 * 4) / 256

theorem mqaK_le {sz : Sizes} {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv}
    (hValid : MqaLogitsIn.Valid sz.L inp) (cidX i : Nat) :
    mqaK inp cidX i ≤ (sz.Skv + 255) / 256 := by
  unfold mqaK
  dsimp only
  have hke : max (min (mqaKeOf inp (2 * (cidX + i * 132))) sz.Skv)
      (min (mqaKeOf inp (2 * (cidX + i * 132) + 1)) sz.Skv) ≤ sz.Skv :=
    max_le (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  omega

private theorem mqaK_bounds {sz : Sizes} {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv}
    (hValid : MqaLogitsIn.Valid sz.L inp) (hSq : 0 < sz.Sq) (cidX i : Nat) :
    let q0 := 2 * (cidX + i * 132)
    let ks := min (min (mqaKsOf inp q0) sz.Skv) (mqaKsOf inp (q0 + 1))
    let ke := max (min (mqaKeOf inp q0) sz.Skv) (min (mqaKeOf inp (q0 + 1)) sz.Skv)
    ks ≤ ke ∧ ke ≤ sz.Skv ∧ mqaKsOf inp q0 ≤ sz.Skv ∧ mqaKsOf inp (q0 + 1) ≤ sz.Skv ∧
    mqaKeOf inp q0 ≤ sz.Skv ∧ mqaKeOf inp (q0 + 1) ≤ sz.Skv := by
  have hv0 := hValid ⟨min (2 * (cidX + i * 132)) (sz.Sq - 1), by omega⟩
  have hv1 := hValid ⟨min (2 * (cidX + i * 132) + 1) (sz.Sq - 1), by omega⟩
  obtain ⟨hs0, he0, _⟩ := hv0
  obtain ⟨hs1, he1, _⟩ := hv1
  have hle0 : mqaKsOf inp (2 * (cidX + i * 132)) ≤ mqaKeOf inp (2 * (cidX + i * 132)) := by
    simp only [mqaKsOf, mqaKeOf, hSq, ↓reduceDIte]; exact hs0
  have hle1 : mqaKsOf inp (2 * (cidX + i * 132) + 1) ≤ mqaKeOf inp (2 * (cidX + i * 132) + 1) := by
    simp only [mqaKsOf, mqaKeOf, hSq, ↓reduceDIte]; exact hs1
  have hke0 : mqaKeOf inp (2 * (cidX + i * 132)) ≤ sz.Skv := by
    simp only [mqaKeOf, hSq, ↓reduceDIte]; exact he0
  have hke1 : mqaKeOf inp (2 * (cidX + i * 132) + 1) ≤ sz.Skv := by
    simp only [mqaKeOf, hSq, ↓reduceDIte]; exact he1
  dsimp only
  omega

private theorem prefixSum_le_mul {K : Nat → Nat} {B : Nat} (hB : ∀ i, K i ≤ B) :
    ∀ n, prefixSum K n ≤ n * B := by
  intro n
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum]
    have := hB n
    have : (n + 1) * B = n * B + B := by rw [Nat.add_mul, Nat.one_mul]
    omega

theorem mqa_prefixSum_lt {sz : Sizes} {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv}
    (hValid : MqaLogitsIn.Valid sz.L inp)
    (hTotal : ((sz.Sq + 1) / 2 + 131) / 132 * ((sz.Skv + 255) / 256) < 4294967296)
    (cidX : Nat) :
    prefixSum (mqaK inp cidX) (mqaN sz.Sq cidX) < 4294967296 := by
  have hN_le : mqaN sz.Sq cidX ≤ ((sz.Sq + 1) / 2 + 131) / 132 := by
    unfold mqaN; split_ifs <;> omega
  have h1 := prefixSum_le_mul (mqaK_le hValid cidX) (mqaN sz.Sq cidX)
  have h2 := Nat.mul_le_mul_right ((sz.Skv + 255) / 256) hN_le
  omega

/-- Concrete injective TMA copy-slot assignment matching `Summary.lean`'s exact slot polynomials. -/
def mqaKvSlotA (K : Nat → Nat) (i k : Nat) : Nat :=
  if k < K i / 4 * 4 then
    let base :=
      if k % 4 = 0 then 212992
      else if k % 4 = 1 then 241664
      else if k % 4 = 2 then 269312
      else 296960
    base + 512 + 67108864 * (k / 4) + 288230376151711744 * i
  else
    let r := k - K i / 4 * 4
    let base :=
      if r = 0 then 332800
      else if r = 1 then 363520
      else 396288
    base + 512 + 67108864 * i

def mqaKvSlotB (K : Nat → Nat) (i k : Nat) : Nat :=
  if k < K i / 4 * 4 then
    let base :=
      if k % 4 = 0 then 217088
      else if k % 4 = 1 then 245760
      else if k % 4 = 2 then 273408
      else 301056
    base + 512 + 67108864 * (k / 4) + 288230376151711744 * i
  else
    let r := k - K i / 4 * 4
    let base :=
      if r = 0 then 336896
      else if r = 1 then 367616
      else 400384
    base + 512 + 67108864 * i

def mqaTagOf (K : Nat → Nat) (sl : Nat) : Option Mqa2CopyTag :=
  let lo := sl % 67108864
  let mid := (sl / 67108864) % 4294967296
  let hi := sl / 288230376151711744
  let i1 := sl / 67108864
  if lo = 97792 then some .q0A
  else if lo = 101888 then some .q0B
  else if lo = 171520 then some (.qA i1)
  else if lo = 176640 then some (.qB i1)
  else if lo = 213504 then some (.kvA hi (4 * mid + 0))
  else if lo = 217600 then some (.kvB hi (4 * mid + 0))
  else if lo = 242176 then some (.kvA hi (4 * mid + 1))
  else if lo = 246272 then some (.kvB hi (4 * mid + 1))
  else if lo = 269824 then some (.kvA hi (4 * mid + 2))
  else if lo = 273920 then some (.kvB hi (4 * mid + 2))
  else if lo = 297472 then some (.kvA hi (4 * mid + 3))
  else if lo = 301568 then some (.kvB hi (4 * mid + 3))
  else if lo = 333312 then some (.kvA i1 (K i1 / 4 * 4 + 0))
  else if lo = 337408 then some (.kvB i1 (K i1 / 4 * 4 + 0))
  else if lo = 364032 then some (.kvA i1 (K i1 / 4 * 4 + 1))
  else if lo = 368128 then some (.kvB i1 (K i1 / 4 * 4 + 1))
  else if lo = 396800 then some (.kvA i1 (K i1 / 4 * 4 + 2))
  else if lo = 400896 then some (.kvB i1 (K i1 / 4 * 4 + 2))
  else none

def mkMqaSlots (N : Nat) (K : Nat → Nat) (hK : ∀ i < N, K i < 4294967296) : Mqa2Slots N K where
  q0A := 97280 + 512
  q0B := 101376 + 512
  qA := fun i => 171008 + 512 + 67108864 * i
  qB := fun i => 176128 + 512 + 67108864 * i
  kvA := mqaKvSlotA K
  kvB := mqaKvSlotB K
  tagOf := mqaTagOf K
  tag_q0A := by unfold mqaTagOf; simp
  tag_q0B := by unfold mqaTagOf; simp
  tag_qA := fun i _ => by
    unfold mqaTagOf
    have hlo : (171008 + 512 + 67108864 * i) % 67108864 = 171520 := by omega
    have hi1 : (171008 + 512 + 67108864 * i) / 67108864 = i := by omega
    simp [hlo, hi1]
  tag_qB := fun i _ => by
    unfold mqaTagOf
    have hlo : (176128 + 512 + 67108864 * i) % 67108864 = 176640 := by omega
    have hi1 : (176128 + 512 + 67108864 * i) / 67108864 = i := by omega
    simp [hlo, hi1]
  tag_kvA := fun i hi k hk => by
    have hKi := hK i hi
    unfold mqaKvSlotA
    by_cases hlt : k < K i / 4 * 4
    · simp only [hlt, ↓reduceIte]
      by_cases h0 : k % 4 = 0
      · simp only [h0, ↓reduceIte]; unfold mqaTagOf
        have hlo : (212992 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 213504 := by omega
        have hmid : (212992 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
        have hhi : (212992 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
        simp [hlo, hmid, hhi]; omega
      · by_cases h1 : k % 4 = 1
        · simp only [h0, h1, ↓reduceIte]; unfold mqaTagOf
          have hlo : (241664 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 242176 := by omega
          have hmid : (241664 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
          have hhi : (241664 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
          simp [hlo, hmid, hhi]; omega
        · by_cases h2 : k % 4 = 2
          · simp only [h0, h1, h2, ↓reduceIte]; unfold mqaTagOf
            have hlo : (269312 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 269824 := by omega
            have hmid : (269312 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
            have hhi : (269312 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
            simp [hlo, hmid, hhi]; omega
          · simp only [h0, h1, h2, ↓reduceIte]; unfold mqaTagOf
            have hlo : (296960 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 297472 := by omega
            have hmid : (296960 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
            have hhi : (296960 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
            simp [hlo, hmid, hhi]; omega
    · simp only [hlt, ↓reduceIte]
      by_cases r0 : k - K i / 4 * 4 = 0
      · simp only [r0, ↓reduceIte]; unfold mqaTagOf
        have hlo : (332800 + 512 + 67108864 * i) % 67108864 = 333312 := by omega
        have hi1 : (332800 + 512 + 67108864 * i) / 67108864 = i := by omega
        simp [hlo, hi1]; omega
      · by_cases r1 : k - K i / 4 * 4 = 1
        · simp only [r0, r1, ↓reduceIte]; unfold mqaTagOf
          have hlo : (363520 + 512 + 67108864 * i) % 67108864 = 364032 := by omega
          have hi1 : (363520 + 512 + 67108864 * i) / 67108864 = i := by omega
          simp [hlo, hi1]; omega
        · simp only [r0, r1, ↓reduceIte]; unfold mqaTagOf
          have hlo : (396288 + 512 + 67108864 * i) % 67108864 = 396800 := by omega
          have hi1 : (396288 + 512 + 67108864 * i) / 67108864 = i := by omega
          simp [hlo, hi1]; omega
  tag_kvB := fun i hi k hk => by
    have hKi := hK i hi
    unfold mqaKvSlotB
    by_cases hlt : k < K i / 4 * 4
    · simp only [hlt, ↓reduceIte]
      by_cases h0 : k % 4 = 0
      · simp only [h0, ↓reduceIte]; unfold mqaTagOf
        have hlo : (217088 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 217600 := by omega
        have hmid : (217088 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
        have hhi : (217088 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
        simp [hlo, hmid, hhi]; omega
      · by_cases h1 : k % 4 = 1
        · simp only [h0, h1, ↓reduceIte]; unfold mqaTagOf
          have hlo : (245760 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 246272 := by omega
          have hmid : (245760 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
          have hhi : (245760 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
          simp [hlo, hmid, hhi]; omega
        · by_cases h2 : k % 4 = 2
          · simp only [h0, h1, h2, ↓reduceIte]; unfold mqaTagOf
            have hlo : (273408 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 273920 := by omega
            have hmid : (273408 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
            have hhi : (273408 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
            simp [hlo, hmid, hhi]; omega
          · simp only [h0, h1, h2, ↓reduceIte]; unfold mqaTagOf
            have hlo : (301056 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) % 67108864 = 301568 := by omega
            have hmid : (301056 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 67108864 % 4294967296 = k / 4 := by omega
            have hhi : (301056 + 512 + 67108864 * (k / 4) + 288230376151711744 * i) / 288230376151711744 = i := by omega
            simp [hlo, hmid, hhi]; omega
    · simp only [hlt, ↓reduceIte]
      by_cases r0 : k - K i / 4 * 4 = 0
      · simp only [r0, ↓reduceIte]; unfold mqaTagOf
        have hlo : (336896 + 512 + 67108864 * i) % 67108864 = 337408 := by omega
        have hi1 : (336896 + 512 + 67108864 * i) / 67108864 = i := by omega
        simp [hlo, hi1]; omega
      · by_cases r1 : k - K i / 4 * 4 = 1
        · simp only [r0, r1, ↓reduceIte]; unfold mqaTagOf
          have hlo : (367616 + 512 + 67108864 * i) % 67108864 = 368128 := by omega
          have hi1 : (367616 + 512 + 67108864 * i) / 67108864 = i := by omega
          simp [hlo, hi1]; omega
        · simp only [r0, r1, ↓reduceIte]; unfold mqaTagOf
          have hlo : (400384 + 512 + 67108864 * i) % 67108864 = 400896 := by omega
          have hi1 : (400384 + 512 + 67108864 * i) / 67108864 = i := by omega
          simp [hlo, hi1]; omega

/-! ## 3. Exact `SymTerm` Templates Matching `Summary.lean` by `rfl` -/

def m_t0 : SymTerm :=
  .app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 1)) (.const 1)
def m_t1 : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) m_t0)
def m_t2 : SymTerm :=
  .app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .ctaidX)) (.const 132))
def m_t3 : SymTerm :=
  .app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
    (.app2 (.ibin .div ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) m_t0) m_t2)
        (.const 131))
      (.const 132))
def m_t4 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) m_t3 (.const 1)

def mkDiv3Cvt (x : SymTerm) : SymTerm :=
  .app1 (.cvt false .w64 false .w32 .w32)
    (.app2 (.shr ⟨.u, .w64⟩) (.app2 (.mulWide ⟨.u, .w32⟩) x (.const 2863311531)) (.const 33))

def mkDiv3CvtData (x : SymTerm) : SymTerm :=
  .app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
    (.int false .w32) (.int false .w64) .w32 .w64)
    (.app2 (.shr ⟨.u, .w64⟩) (.app2 (.mulWide ⟨.u, .w32⟩) x (.const 2863311531)) (.const 33))

def mkStage8 (x q : SymTerm) : SymTerm :=
  .app2 (.shl ⟨.b, .w32⟩)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) x (.app2 (.ibin .mulLo ⟨.s, .w32⟩) q (.const 3)))
    (.const 3)

def mkEq64 (a : SymTerm) (c : ℤ) : SymTerm :=
  .app2 (.setp .eq ⟨.s, .w64⟩) a (.const c)

private def mkAnd1 (q : SymTerm) : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩) q (.const 1)

def mkNotAnd1 (q : SymTerm) : SymTerm :=
  .app2 (.ibin .and ⟨.b, .w32⟩) (.app1 (.iun .not ⟨.b, .w32⟩) q) (.const 1)

def m_t6 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 1)
def m_t7 : SymTerm := mkDiv3Cvt m_t6
def m_t8 : SymTerm := mkStage8 m_t6 m_t7
def m_t9 : SymTerm := mkEq64 m_t8 0
def m_t10 : SymTerm := mkAnd1 m_t7
def m_t11 : SymTerm := .app2 (.setp .le ⟨.s, .w64⟩) (.const 0) (.var (.iter 0))
def m_t17 : SymTerm := mkEq64 m_t8 8
def m_t20 : SymTerm := mkEq64 m_t8 16

def m_t25 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295)

def mkCtaQIdx (v : Var) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var v) (.const 132))

def mkKvTrips (v : Var) : SymTerm :=
  let q0 := .app2 (.shl ⟨.b, .w32⟩) (mkCtaQIdx v) (.const 1)
  let off0 := .app2 (.mulWide ⟨.u, .w32⟩) (.app2 (.ibin .min ⟨.u, .w32⟩) q0 m_t25) (.const 4)
  let off1 := .app2 (.mulWide ⟨.u, .w32⟩)
    (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .or ⟨.b, .w32⟩) q0 (.const 1)) m_t25) (.const 4)
  let ks := .app2 (.ibin .min ⟨.u, .w32⟩)
    (.app2 (.ibin .min ⟨.u, .w32⟩)
      (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 16 .w64)) off0))
      (.var (.param 4 .w32)))
    (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 16 .w64)) off1))
  let ke := .app2 (.ibin .max ⟨.u, .w32⟩)
    (.app2 (.ibin .min ⟨.u, .w32⟩)
      (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 24 .w64)) off0))
      (.var (.param 4 .w32)))
    (.app2 (.ibin .min ⟨.u, .w32⟩)
      (.app1 (.initCell .w32) (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 24 .w64)) off1))
      (.var (.param 4 .w32)))
  .app2 (.shr ⟨.u, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.ibin .sub ⟨.s, .w32⟩) (.const 255)
        (.app2 (.ibin .and ⟨.b, .w32⟩) ks (.const 4294967292)))
      ke)
    (.const 8)

def m_t30 : SymTerm := mkKvTrips (.iter 0)
def m_t31 : SymTerm := .app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) m_t30 (.const 0))
def m_t32 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) m_t30
def m_t33 : SymTerm := .app2 (.ibin .sub ⟨.s, .w64⟩) m_t32 (.const 1)
def m_t34 : SymTerm := .app2 (.ibin .max ⟨.s, .w64⟩) (.const 0) m_t33
def m_t35 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) m_t34 (.const 1)

def m_t37 : SymTerm := .app2 (.carried 422 3 1948) (.const 0) (.var (.iter 0))
def m_t38 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 1)) m_t37
def m_t39 : SymTerm := mkDiv3CvtData m_t38
def m_t40 : SymTerm := mkStage8 m_t38 m_t39
def m_t41 : SymTerm := mkEq64 m_t40 0
def m_t42 : SymTerm := mkAnd1 m_t39
def m_t85 : SymTerm := mkEq64 m_t40 8
def m_t96 : SymTerm := mkEq64 m_t40 16

def m_t51 : SymTerm := mkKvTrips (.bound 900000)
def m_t52 : SymTerm := .app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) m_t51 (.const 0))
def m_t65 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0)
      (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) m_t51) (.const 1)))
    (.const 1)
def m_t107 : SymTerm :=
  .app3 (.reduce .iadd 900000) (.const 0) (.var (.iter 0)) (.app3 .selp m_t52 m_t65 (.const 0))
def m_t108 : SymTerm :=
  .app2 (.zbin .add .int) m_t107 (.app3 .selp m_t11 (.var (.iter 1)) (.const 0))
def m_t109 : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w64⟩)
    (.app2 (.zbin .add .int) m_t107
      (.app3 .selp m_t11 (.app2 (.zbin .add .int) (.var (.iter 1)) (.const 1)) (.const 0)))
    (.const 1)

def m_t114 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) m_t6 (.const 1)
def m_t115 : SymTerm := mkDiv3Cvt m_t114
def m_t116 : SymTerm := mkStage8 m_t114 m_t115
def m_t117 : SymTerm := mkEq64 m_t116 0
def m_t118 : SymTerm := mkNotAnd1 m_t115
def m_t119 : SymTerm := mkEq64 m_t116 8
def m_t120 : SymTerm := mkEq64 m_t116 16
def m_t121 : SymTerm :=
  .app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (mkCtaQIdx (.iter 0)) (.const 132)) m_t0)
def m_t122 : SymTerm := .app2 (.pbin .and) m_t121 m_t117
def m_t131 : SymTerm := .app2 (.pbin .and) m_t121 m_t119
def m_t134 : SymTerm := .app2 (.pbin .and) m_t121 m_t120
def m_t123 : SymTerm := .app2 (.zbin .mul .int) (.const 67108864) (.var (.iter 0))
def mkSlotOuter (base : ℤ) : SymTerm :=
  .app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.const base) (.var .tid)) m_t123
def m_t124 : SymTerm := mkSlotOuter 171008
def m_t137 : SymTerm := mkSlotOuter 176128

def m_t138 : SymTerm :=
  .app2 (.setp .lt ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) m_t30 (.const 4294967295)) (.const 3)
def m_t139 : SymTerm := .app2 (.pbin .and) m_t31 (.app1 .pnot m_t138)
def m_t140 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) m_t30 (.const 3)
def m_t141 : SymTerm :=
  .app1 (.cvt true .w32 false .w64 .w64)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) m_t30 m_t140) (.const 4294967292))
def m_t142 : SymTerm :=
  .app2 (.ibin .max ⟨.s, .w64⟩) (.const 0) (.app2 (.ibin .div ⟨.s, .w64⟩) m_t141 (.const 4))
def m_t143 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) m_t142 (.const 1)

def m_t145 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 4)
def m_t146 : SymTerm := .app2 (.carried 118 3 1952) (.const 0) (.var (.iter 0))

def m_t147 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) m_t145 m_t146
def m_t148 : SymTerm := mkDiv3CvtData m_t147
def m_t149 : SymTerm := mkStage8 m_t147 m_t148
def m_t150 : SymTerm := mkEq64 m_t149 0
def m_t151 : SymTerm := mkNotAnd1 m_t148
def m_t286 : SymTerm := mkEq64 m_t149 8
def m_t327 : SymTerm := mkEq64 m_t149 16

def m_t368 : SymTerm := .app2 (.zbin .mul .int) (.const 67108864) (.var (.iter 1))
def m_t369 : SymTerm := .app2 (.zbin .mul .int) (.const 288230376151711744) (.var (.iter 0))
def mkSlotInner (base : ℤ) : SymTerm :=
  .app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.app2 (.zbin .add .int) (.const base) (.var .tid)) m_t368) m_t369

def m_t381 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) m_t145 (.const 1)) m_t146
def m_t382 : SymTerm := mkDiv3CvtData m_t381
def m_t383 : SymTerm := mkStage8 m_t381 m_t382
def m_t384 : SymTerm := mkEq64 m_t383 0
def m_t385 : SymTerm := mkNotAnd1 m_t382
def m_t388 : SymTerm := mkEq64 m_t383 8
def m_t391 : SymTerm := mkEq64 m_t383 16

def m_t399 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) m_t145 (.const 2)) m_t146
def m_t400 : SymTerm := mkDiv3CvtData m_t399
def m_t401 : SymTerm := mkStage8 m_t399 m_t400
def m_t402 : SymTerm := mkEq64 m_t401 0
def m_t403 : SymTerm := mkNotAnd1 m_t400
def m_t406 : SymTerm := mkEq64 m_t401 8
def m_t409 : SymTerm := mkEq64 m_t401 16

def m_t417 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) m_t145 (.const 3)) m_t146
def m_t418 : SymTerm := mkDiv3CvtData m_t417
def m_t419 : SymTerm := mkStage8 m_t417 m_t418
def m_t420 : SymTerm := mkEq64 m_t419 0
def m_t421 : SymTerm := mkNotAnd1 m_t418
def m_t422 : SymTerm := mkEq64 m_t419 8
def m_t423 : SymTerm := mkEq64 m_t419 16

def m_t429 : SymTerm := .app2 (.pbin .and) m_t31 (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) m_t140 (.const 0)))
def m_t430 : SymTerm := .app3 .selp m_t138 (.const 0) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) m_t143 (.const 4))
def m_t431 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) m_t430 m_t146
def m_t432 : SymTerm := mkDiv3CvtData m_t431
def m_t433 : SymTerm := mkStage8 m_t431 m_t432
def m_t434 : SymTerm := .app2 (.pbin .and) m_t429 (mkEq64 m_t433 0)
def m_t435 : SymTerm := mkNotAnd1 m_t432
def m_t441 : SymTerm := .app2 (.pbin .and) m_t429 (mkEq64 m_t433 8)
def m_t446 : SymTerm := .app2 (.pbin .and) m_t429 (mkEq64 m_t433 16)

def m_t459 : SymTerm := .app2 (.pbin .and) m_t429 (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) m_t140 (.const 1)))
def m_t460 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) m_t430 (.const 1)) m_t146
def m_t461 : SymTerm := mkDiv3CvtData m_t460
def m_t462 : SymTerm := mkStage8 m_t460 m_t461
def m_t463 : SymTerm := .app2 (.pbin .and) m_t459 (mkEq64 m_t462 0)
def m_t464 : SymTerm := mkNotAnd1 m_t461
def m_t467 : SymTerm := .app2 (.pbin .and) m_t459 (mkEq64 m_t462 8)
def m_t470 : SymTerm := .app2 (.pbin .and) m_t459 (mkEq64 m_t462 16)

def m_t478 : SymTerm := .app2 (.pbin .and) m_t459 (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) m_t140 (.const 2)))
def m_t479 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) m_t430 (.const 2)) m_t146
def m_t480 : SymTerm := mkDiv3CvtData m_t479
def m_t481 : SymTerm := mkStage8 m_t479 m_t480
def m_t482 : SymTerm := .app2 (.pbin .and) m_t478 (mkEq64 m_t481 0)
def m_t483 : SymTerm := mkNotAnd1 m_t480
def m_t484 : SymTerm := .app2 (.pbin .and) m_t478 (mkEq64 m_t481 8)
def m_t485 : SymTerm := .app2 (.pbin .and) m_t478 (mkEq64 m_t481 16)

/-! ## 4. `evalValWith` Arithmetic Primitives & FastDivmod3 Lemmas -/

private theorem ity_read_mod (bas : Basic) (w : Width) (z : ℤ) :
    ITy.read ⟨bas, w⟩ z % (2 ^ w.bits : ℤ) = z % (2 ^ w.bits : ℤ) := by
  unfold ITy.read toSigned
  cases bas <;> simp only [reduceCtorEq, ↓reduceIte]
  · split_ifs
    · rw [show z - (2 ^ w.bits : ℤ) = z + (-1) * (2 ^ w.bits : ℤ) by ring, Int.add_mul_emod_self_right]
    · rfl

theorem evW_const {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (z : ℤ) :
    DlfSummary.evalValWith onC allowR env M₀ (.const z) = some (.int z) := rfl

theorem evW_var {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {v : Var} {val : Val 𝕜}
    (h : env v = some val) :
    DlfSummary.evalValWith onC allowR env M₀ (.var v) = some val := by
  simp [DlfSummary.evalValWith, h]

theorem evW_add_32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hxy : x + y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) =
      some (.int ((x + y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.add_emod, ity_read_mod bas .w32 x, ity_read_mod bas .w32 y, ← Int.add_emod]
  simp only [Width.bits]
  have : ((x : ℤ) + (y : ℤ)) % 2 ^ 32 = ((x + y : ℕ) : ℤ) := by omega
  exact this

theorem evW_add_32_mod {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨bas, .w32⟩) a b) =
      some (.int ((x + y) % 2 ^ 32)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.add_emod, ity_read_mod bas .w32 x, ity_read_mod bas .w32 y, ← Int.add_emod]
  rfl

theorem evW_sub_32_mod {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) =
      some (.int ((x - y) % 2 ^ 32)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.sub_emod, ity_read_mod bas .w32 x, ity_read_mod bas .w32 y, ← Int.sub_emod]
  rfl

private theorem evW_sub_32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hle : y ≤ x) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .sub ⟨bas, .w32⟩) a b) =
      some (.int ((x - y : ℕ) : ℤ)) := by
  rw [evW_sub_32_mod ha hb]; congr 2; omega

theorem evW_mulLo_32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hxy : x * y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .mulLo ⟨bas, .w32⟩) a b) =
      some (.int ((x * y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.mul_emod, ity_read_mod bas .w32 x, ity_read_mod bas .w32 y, ← Int.mul_emod]
  simp only [Width.bits]
  rw [show (x : ℤ) * (y : ℤ) = ((x * y : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxy)

private theorem evW_mulWide_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) a b) =
      some (.int ((x * y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hprod : x * y < 2 ^ 64 := by nlinarith
  rw [show (x : ℤ) * (y : ℤ) = ((x * y : ℕ) : ℤ) by push_cast; rfl]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hprod)

theorem evW_shr_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 32) (hs : s < 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const s)) =
      some (.int ((x / 2 ^ s : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
    reduceCtorEq, ↓reduceIte, bitsOf,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (s : ℤ) < 2 ^ 32),
    Int.toNat_natCast, show min s 32 = s by omega, Nat.shiftRight_eq_div_pow,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  have hlt : x / 2 ^ s < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [show (2 : ℤ) ^ s = ((2 ^ s : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_ediv]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evW_shr_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x < 2 ^ 64) (hs : s < 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shr ⟨.u, .w64⟩) a (.const s)) =
      some (.int ((x / 2 ^ s : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, ITy.read, Width.bits,
    reduceCtorEq, ↓reduceIte, bitsOf,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 64),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (s : ℤ) < 2 ^ 32),
    Int.toNat_natCast, show min s 64 = s by omega, Nat.shiftRight_eq_div_pow,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  have hlt : x / 2 ^ s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  rw [show (2 : ℤ) ^ s = ((2 ^ s : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_ediv]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evW_shl_b32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x s : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx : x * 2 ^ s < 2 ^ 32) (hs : s < 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shl ⟨.b, .w32⟩) a (.const s)) =
      some (.int ((x * 2 ^ s : ℕ) : ℤ)) := by
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hxlt : x < 2 ^ 32 := by nlinarith
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits, bitsOf,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxlt : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (s : ℤ) < 2 ^ 32),
    Int.toNat_natCast, show min s 32 = s by omega, Nat.shiftLeft_eq,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx)

theorem evW_and_b32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) a b) =
      some (.int ((x &&& y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy : (y : ℤ) < 2 ^ 32),
    Int.toNat_natCast, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hlt : x &&& y < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left hx
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evW_or_b32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) a b) =
      some (.int ((x ||| y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    bitsOf, Width.bits, reduceCtorEq, ↓reduceIte,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy : (y : ℤ) < 2 ^ 32),
    Int.toNat_natCast, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hlt : x ||| y < 2 ^ 32 := Nat.or_lt_two_pow hx hy
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evW_min_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) a b) =
      some (.int ((min x y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hlt : min x y < 2 ^ 32 := lt_of_le_of_lt (Nat.min_le_left _ _) hx
  rw [show min (x : ℤ) (y : ℤ) = ((min x y : ℕ) : ℤ) by omega]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evW_max_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .max ⟨.u, .w32⟩) a b) =
      some (.int ((max x y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    Width.bits, reduceCtorEq, ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq]
  have hlt : max x y < 2 ^ 32 := max_lt hx hy
  rw [show max (x : ℤ) (y : ℤ) = ((max x y : ℕ) : ℤ) by omega]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

theorem evW_add_64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hxy : x + y < 2 ^ 64) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨bas, .w64⟩) a b) =
      some (.int ((x + y : ℕ) : ℤ)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.add_emod, ity_read_mod bas .w64 x, ity_read_mod bas .w64 y, ← Int.add_emod]
  simp only [Width.bits]
  have : ((x : ℤ) + (y : ℤ)) % 2 ^ 64 = ((x + y : ℕ) : ℤ) := by omega
  exact this

private theorem evW_add_64_mod {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .add ⟨bas, .w64⟩) a b) =
      some (.int ((x + y) % 2 ^ 64)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.add_emod, ity_read_mod bas .w64 x, ity_read_mod bas .w64 y, ← Int.add_emod]
  rfl

private theorem evW_sub_64_mod {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .sub ⟨bas, .w64⟩) a b) =
      some (.int ((x - y) % 2 ^ 64)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  rw [Int.sub_emod, ity_read_mod bas .w64 x, ity_read_mod bas .w64 y, ← Int.sub_emod]
  rfl

theorem evW_cvt_u32_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) =
      some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  omega

private theorem evW_cvt_u64_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.cvt false .w64 false .w32 .w32) a) =
      some (.int x) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.map_some, Option.some.injEq, Val.int.injEq]
  omega

theorem toSigned_w64_of_lt {x : ℤ} (hhi : x < 2 ^ 63) : toSigned .w64 x = x := by
  unfold toSigned; rw [if_neg]; simp only [Width.bits]; omega

theorem toSigned_of_nat_lt {w : Width} {x : ℕ} (hx : x < 2 ^ (w.bits - 1)) :
    toSigned w (x : ℤ) = (x : ℤ) := by
  unfold toSigned; rw [if_neg]
  have : (x : ℤ) < (2 : ℤ) ^ (w.bits - 1) := by exact_mod_cast hx
  omega

theorem evW_cvtData_u32_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀
      (.app1 (.cvtData none { rnd := none, ftz := false, sat := false, approx := false, full := false }
        (.int false .w32) (.int false .w64) .w32 .w64) a) =
      some (.int x) := by
  rw [DlfSummary.evalValWith, ha]
  change some (Val.int ((x : ℤ) % 2 ^ 32)) = some (Val.int (x : ℤ))
  exact congrArg (fun z => some (Val.int z)) (by omega)

theorem evW_cvt_s32_u64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hx0 : 0 ≤ x) (hx1 : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) =
      some (.int (toSigned .w32 x % 2 ^ 64)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Fn1.eval, Width.bits, Bool.false_eq_true, true_and, false_and,
    ↓reduceIte, Option.map_some, Option.some.injEq, Val.int.injEq,
    Int.emod_eq_of_lt hx0 hx1, Int.emod_emod]

theorem evW_div_s64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hlo : -(2 ^ 63 : ℤ) < x) (hhi : x < 2 ^ 63) (hy : 0 < y ∧ y < 2 ^ 63) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .div ⟨.s, .w64⟩) a b) =
      some (.int ((x.tdiv y) % 2 ^ 64)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    toSigned_w64_of_lt hhi, toSigned_w64_of_lt hy.2]
  simp only [Width.bits, show y ≠ 0 by omega, show ¬(x = -2 ^ (64 - 1) ∧ y = -1) by omega,
    and_false, or_false, ↓reduceIte, Option.map_some]

theorem evW_max_s64_signed {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hxlo : -(2 ^ 63 : ℤ) ≤ x) (hxhi : x < 2 ^ 63)
    (hylo : -(2 ^ 63 : ℤ) ≤ y) (hyhi : y < 2 ^ 63) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.ibin .max ⟨.s, .w64⟩) a b) =
      some (.int ((max x y) % 2 ^ 64)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
    toSigned_w64_of_lt hxhi, toSigned_w64_of_lt hyhi, Width.bits, Option.map_some]

private theorem evW_setp_eq {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {w : Width} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ (w.bits - 1)) (hy : y < 2 ^ (w.bits - 1)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.s, w⟩) a b) =
      some (.int (if x = y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    toSigned_of_nat_lt hx, toSigned_of_nat_lt hy,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : x = y <;> simp [h]

theorem evW_setp_eq_s32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.s, .w32⟩) a b) =
      some (.int (if x = y then 1 else 0)) :=
  evW_setp_eq (w := .w32) ha hb hx hy

theorem evW_setp_eq_s64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) a b) =
      some (.int (if x = y then 1 else 0)) :=
  evW_setp_eq (w := .w64) ha hb hx hy

theorem evW_setp_ge_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .ge ⟨.u, .w32⟩) a b) =
      some (.int (if y ≤ x then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits, reduceCtorEq,
    ↓reduceIte, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy : (y : ℤ) < 2 ^ 32)]
  by_cases h : y ≤ x <;> simp [h, show ((x : ℤ) ≥ (y : ℤ)) ↔ y ≤ x by omega]

theorem evW_setp_lt_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) a b) =
      some (.int (if x < y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval, Width.bits, reduceCtorEq,
    ↓reduceIte, Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hx : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hy : (y : ℤ) < 2 ^ 32)]
  by_cases h : x < y <;> simp [h]

private theorem evW_setp_le_s64 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y))
    (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) a b) =
      some (.int (if x ≤ y then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval,
    toSigned_of_nat_lt (w := .w64) hx, toSigned_of_nat_lt (w := .w64) hy,
    Cmp.eval, Option.map_some, Option.some.injEq, Val.int.injEq]
  by_cases h : x ≤ y <;> simp [h]

theorem evW_pnot {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {p : Prop} [Decidable p]
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int (if p then 1 else 0))) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 .pnot a) = some (.int (if ¬p then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
    Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval]
  by_cases hp : p <;> simp [hp]

theorem evW_pand {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {p q : Prop} [Decidable p] [Decidable q]
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int (if p then 1 else 0)))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int (if q then 1 else 0))) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.pbin .and) a b) =
      some (.int (if p ∧ q then 1 else 0)) := by
  simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, hb, Option.bind_some,
    Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte, Fn2.eval]
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem evW_zadd {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.zbin .add .int) a b) = some (.int (x + y)) := by
  simp [DlfSummary.evalValWith, ha, hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

theorem evW_zmul {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {x y : ℤ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x))
    (hb : DlfSummary.evalValWith onC allowR env M₀ b = some (.int y)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app2 (.zbin .mul .int) a b) = some (.int (x * y)) := by
  simp [DlfSummary.evalValWith, ha, hb, Fn2.evalVal, ZBin.evalInt, ZTy.holds]

private theorem evW_initCell_w32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {addr v : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int addr))
    (hld : M₀.load addr .w32 = some (.int v)) :
    DlfSummary.evalValWith onC allowR env M₀ (.app1 (.initCell .w32) a) = some (.int v) := by
  simp [DlfSummary.evalValWith, ha, Fn1.evalVal, Fn1.isData, hld]

theorem evW_not_and1_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {q : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int q)) (hq : q < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (mkNotAnd1 a) =
      some (.int ((parNat ((q : ℤ) - 1) : ℕ) : ℤ)) := by
  unfold mkNotAnd1
  have hnot : DlfSummary.evalValWith onC allowR env M₀ (.app1 (.iun .not ⟨.b, .w32⟩) a) =
      some (.int (((2 ^ 32 - 1 - q : ℕ) : ℤ))) := by
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ha, Option.bind_some,
      Fn1.evalVal, Fn1.isData, Bool.false_eq_true, ↓reduceIte, Fn1.eval,
      Width.bits, Option.map_some, Option.some.injEq, Val.int.injEq]
    omega
  have hand := evW_and_b32 hnot (evW_const 1) (by omega) (by decide)
  rw [hand]; congr 2
  have h1 : (2 ^ 32 - 1 - q) &&& 1 = (2 ^ 32 - 1 - q) % 2 := Nat.and_one_is_mod _
  rw [h1]; unfold parNat; omega

theorem evW_and1_u32 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {q : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int q)) (hq : q < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (mkAnd1 a) =
      some (.int ((parNat (q : ℤ) : ℕ) : ℤ)) := by
  unfold mkAnd1
  have hand := evW_and_b32 ha (evW_const 1) hq (by decide)
  rw [hand]; congr 2
  rw [Nat.and_one_is_mod]; unfold parNat; omega

private theorem fastDivmod3_exact {x : ℕ} (hx : x < 2 ^ 32) :
    (x * 2863311531) / 2 ^ 33 = x / 3 := by omega

theorem evW_fastDiv3_cvt {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (mkDiv3Cvt a) = some (.int ((x / 3 : ℕ) : ℤ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ (mkStage8 a (mkDiv3Cvt a)) = some (.int (((x % 3) * 8 : ℕ) : ℤ)) := by
  have hm := evW_mulWide_u32 ha (evW_const 2863311531) hx (by decide)
  have hsh := evW_shr_u64 (s := 33) hm (by nlinarith) (by decide)
  rw [fastDivmod3_exact hx] at hsh
  have hq : DlfSummary.evalValWith onC allowR env M₀ (mkDiv3Cvt a) = some (.int ((x / 3 : ℕ) : ℤ)) :=
    evW_cvt_u64_u32 hsh (by omega)
  have hmul3 := evW_mulLo_32 (bas := .s) (y := 3) hq (evW_const 3) (by omega)
  have hsub := evW_sub_32 (bas := .s) ha hmul3 (by omega) hx
  have hshl := evW_shl_b32 (s := 3) hsub (by omega) (by decide)
  have heq : (x - x / 3 * 3) * 2 ^ 3 = (x % 3) * 8 := by omega
  rw [heq] at hshl
  exact ⟨hq, hshl⟩

theorem evW_fastDiv3_cvtData {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    DlfSummary.evalValWith onC allowR env M₀ (mkDiv3CvtData a) = some (.int ((x / 3 : ℕ) : ℤ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ (mkStage8 a (mkDiv3CvtData a)) = some (.int (((x % 3) * 8 : ℕ) : ℤ)) := by
  have hm := evW_mulWide_u32 ha (evW_const 2863311531) hx (by decide)
  have hsh := evW_shr_u64 (s := 33) hm (by nlinarith) (by decide)
  rw [fastDivmod3_exact hx] at hsh
  have hq : DlfSummary.evalValWith onC allowR env M₀ (mkDiv3CvtData a) = some (.int ((x / 3 : ℕ) : ℤ)) :=
    evW_cvtData_u32_u64 hsh (by omega)
  have hmul3 := evW_mulLo_32 (bas := .s) (y := 3) hq (evW_const 3) (by omega)
  have hsub := evW_sub_32 (bas := .s) ha hmul3 (by omega) hx
  have hshl := evW_shl_b32 (s := 3) hsub (by omega) (by decide)
  have heq : (x - x / 3 * 3) * 2 ^ 3 = (x % 3) * 8 := by omega
  rw [heq] at hshl
  exact ⟨hq, hshl⟩

theorem evW_fastDiv3_cvtData_any {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {x : ℕ}
    (ha : DlfSummary.evalValWith onC allowR env M₀ a = some (.int x)) (hx : x < 2 ^ 32) :
    ∃ s < 3, DlfSummary.evalValWith onC allowR env M₀ (mkStage8 a (mkDiv3CvtData a)) = some (.int ((s * 8 : ℕ) : ℤ)) :=
  ⟨x % 3, Nat.mod_lt _ (by decide), (evW_fastDiv3_cvtData ha hx).2⟩

private theorem nat_and_4294967292 (x : Nat) (hx : x < 2 ^ 32) :
    x &&& 4294967292 = x / 4 * 4 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hR : (x / 4 * 4).testBit i = if i < 2 then false else x.testBit i := by
    have h1 : x / 4 * 4 = 2 ^ 2 * (x / 4) + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 2)]
    by_cases hi2 : i < 2
    · simp [hi2]
    · simp only [hi2, ↓reduceIte]
      rw [show (4 : Nat) = 2 ^ 2 by decide, Nat.testBit_div_two_pow, show i - 2 + 2 = i by omega]
  rw [hR]
  by_cases hi2 : i < 2
  · have hm : (4294967292 : Nat).testBit i = false := by interval_cases i <;> decide
    simp [hi2, hm]
  · by_cases hi32 : i < 32
    · have hm : (4294967292 : Nat).testBit i = true := by
        rw [show (4294967292 : Nat) = 2 ^ 2 * (2 ^ 30 - 1) + 0 by decide,
          Nat.testBit_two_pow_mul_add _ (by decide : 0 < 2 ^ 2)]
        simp only [hi2, ↓reduceIte, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi2, hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi2, hxb]

theorem nat_and_3 (x : Nat) : x &&& 3 = x % 4 := by
  have h := Nat.and_two_pow_sub_one_eq_mod x 2
  simpa using h

private theorem nat_or_1_even (x : Nat) : (x * 2) ||| 1 = x * 2 + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false :=
      Nat.testBit_lt_two_pow (by have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
    rw [h1, Bool.or_false]
    rw [show x * 2 = 2 * x by omega]
    simp [Nat.testBit_succ, show (2 * x + 1) / 2 = x by omega]

/-! ## 5. Evaluation of Outer Loop, Inner KV Trips, Carried Folds & WGMMA Reduction -/

structure EnvBase (L : Launch 𝕜) (sz : Sizes) (cidX : Nat) (env : Var → Option (Val 𝕜)) : Prop where
  hp0 : env (.param 0 .w32) = some (.int (sz.Sq : ℤ))
  hp4 : env (.param 4 .w32) = some (.int (sz.Skv : ℤ))
  hp16 : 0 < sz.Sq → env (.param 16 .w64) = some (.int (pBase L 16 : ℤ))
  hp24 : 0 < sz.Sq → env (.param 24 .w64) = some (.int (pBase L 24 : ℤ))
  hcx : env (.sreg .ctaidX) = some (.int (cidX : ℤ))

theorem envBase_rv {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3} {t : Nat}
    (F : DlfPreFacts L M₀ sz inp) (iters : List (Nat × Nat)) :
    EnvBase L sz cid.x (iterListEnv (rvThreadEnv rv L cid t) iters) := by
  refine ⟨?_, ?_, fun hSq => ?_, fun hSq => ?_, ?_⟩ <;>
    simp [iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv,
      F.hload0, F.hload4, F.hload16, F.hload24, *]

theorem evW_t0_t1_t4 {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cidX : Nat} {env : Var → Option (Val 𝕜)}
    (hE : EnvBase L sz cidX env) (hSafe : SafeMqaLaunch sz) (hcid : cidX < 132) :
    DlfSummary.evalValWith onC allowR env M₀ m_t0 = some (.int (((sz.Sq + 1) / 2 : ℕ) : ℤ)) ∧
    DlfSummary.evalValWith onC allowR env M₀ m_t1 = some (.int (if 0 < mqaN sz.Sq cidX then 1 else 0)) ∧
    (0 < mqaN sz.Sq cidX → DlfSummary.evalValWith onC allowR env M₀ m_t4 = some (.int (mqaN sz.Sq cidX : ℤ))) := by
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have ht0 : DlfSummary.evalValWith onC allowR env M₀ m_t0 = some (.int (((sz.Sq + 1) / 2 : ℕ) : ℤ)) := by
    unfold m_t0
    have hadd := evW_add_32 (onC := onC) (allowR := allowR) (M₀ := M₀) (bas := .s) (evW_var hE.hp0) (evW_const (1 : ℕ)) (by omega)
    exact evW_shr_u32 (s := 1) hadd (by omega) (by decide)
  have ht1 : DlfSummary.evalValWith onC allowR env M₀ m_t1 = some (.int (if 0 < mqaN sz.Sq cidX then 1 else 0)) := by
    unfold m_t1
    have hge := evW_setp_ge_u32 (onC := onC) (allowR := allowR) (M₀ := M₀) (evW_var hE.hcx) ht0 (by omega) (by omega)
    have hnot := evW_pnot hge
    rw [hnot]; congr 2
    unfold mqaN
    by_cases hlt : cidX < (sz.Sq + 1) / 2 <;> simp [hlt, show ¬((sz.Sq + 1) / 2 ≤ cidX) ↔ cidX < (sz.Sq + 1) / 2 by omega]
    omega
  refine ⟨ht0, ht1, fun hpos => ?_⟩
  have hlt : cidX < (sz.Sq + 1) / 2 := by unfold mqaN at hpos; split_ifs at hpos <;> omega
  have hNeq : mqaN sz.Sq cidX = ((sz.Sq + 1) / 2 - cidX + 131) / 132 := by unfold mqaN; simp [hlt]
  have ht2 : DlfSummary.evalValWith onC allowR env M₀ m_t2 = some (.int ((cidX + 132 : ℕ) : ℤ)) := by
    unfold m_t2
    exact evW_cvt_u32_u64 (evW_add_32 (bas := .s) (evW_var hE.hcx) (evW_const (132 : ℕ)) (by omega)) (by omega)
  have hcvt0 := evW_cvt_u32_u64 ht0 (by omega)
  have hsub := evW_sub_64_mod (bas := .s) hcvt0 ht2
  have hadd131 : DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) m_t0) m_t2) (.const 131)) =
      some (.int ((((sz.Sq + 1) / 2 - cidX - 1 : ℕ) : ℤ))) := by
    rw [evW_add_64_mod (bas := .s) hsub (evW_const 131)]
    exact congrArg (fun z => some (Val.int z)) (by rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; omega)
  have hdiv := evW_div_s64 hadd131 (evW_const 132) (by omega) (by omega) (by decide)
  have htdiv : ((((sz.Sq + 1) / 2 - cidX - 1 : ℕ) : ℤ).tdiv 132) % 2 ^ 64 =
      ((((sz.Sq + 1) / 2 - cidX - 1) / 132 : ℕ) : ℤ) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]; omega
  rw [htdiv] at hdiv
  have hmax := evW_max_s64_signed (evW_const 0) hdiv (by decide) (by decide) (by omega) (by omega)
  have hmaxeq : max (0 : ℤ) ((((sz.Sq + 1) / 2 - cidX - 1) / 132 : ℕ) : ℤ) % 2 ^ 64 =
      ((((sz.Sq + 1) / 2 - cidX - 1) / 132 : ℕ) : ℤ) := by omega
  rw [hmaxeq] at hmax
  have ht4 := evW_add_64 (bas := .s) hmax (evW_const (1 : ℕ)) (by omega)
  rw [hNeq]
  have heqN : ((sz.Sq + 1) / 2 - cidX - 1) / 132 + 1 = ((sz.Sq + 1) / 2 - cidX + 131) / 132 := by omega
  rw [heqN] at ht4
  exact ht4

theorem evW_mkKvTrips {onC : Nat → Nat → Nat → ℤ → ℤ → Option (Val 𝕜)} {allowR : Bool}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv}
    {cidX i : Nat} {env : Var → Option (Val 𝕜)} {v : Var}
    (F : DlfPreFacts L M₀ sz inp) (hE : EnvBase L sz cidX env) (hSafe : SafeMqaLaunch sz)
    (hcid : cidX < 132) (hi : i < mqaN sz.Sq cidX) (hv : env v = some (.int i)) :
    DlfSummary.evalValWith onC allowR env M₀ (mkKvTrips v) = some (.int (mqaK inp cidX i : ℤ)) := by
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have hSkvLt : sz.Skv < 2 ^ 31 := hSafe.2.2
  have hSqPos : 0 < sz.Sq := by unfold mqaN at hi; split_ifs at hi <;> omega
  have hiLt : cidX + i * 132 < (sz.Sq + 1) / 2 := by unfold mqaN at hi; split_ifs at hi <;> omega
  have hIdx : DlfSummary.evalValWith onC allowR env M₀ (mkCtaQIdx v) = some (.int ((cidX + i * 132 : ℕ) : ℤ)) := by
    unfold mkCtaQIdx
    exact evW_add_32 (bas := .s) (evW_var hE.hcx) (evW_mulLo_32 (bas := .s) (evW_var hv) (evW_const (132 : ℕ)) (by omega)) (by omega)
  have hq0 : DlfSummary.evalValWith onC allowR env M₀ (.app2 (.shl ⟨.b, .w32⟩) (mkCtaQIdx v) (.const 1)) =
      some (.int ((2 * (cidX + i * 132) : ℕ) : ℤ)) := by
    have h := evW_shl_b32 (s := 1) hIdx (by omega) (by decide)
    simpa [Nat.mul_comm] using h
  have ht25 : DlfSummary.evalValWith onC allowR env M₀ m_t25 = some (.int ((sz.Sq - 1 : ℕ) : ℤ)) := by
    unfold m_t25
    have h := evW_add_32_mod (onC := onC) (allowR := allowR) (M₀ := M₀) (bas := .s) (evW_var hE.hp0) (evW_const 4294967295)
    rw [h]; exact congrArg (fun z => some (Val.int z)) (by omega)
  set q0 := 2 * (cidX + i * 132)
  have hq1 : DlfSummary.evalValWith onC allowR env M₀
      (.app2 (.ibin .or ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) (mkCtaQIdx v) (.const 1)) (.const 1)) =
      some (.int ((q0 + 1 : ℕ) : ℤ)) := by
    have h := evW_or_b32 hq0 (evW_const (1 : ℕ)) (by omega) (by decide)
    have hor : q0 ||| 1 = q0 + 1 := by
      have := nat_or_1_even (cidX + i * 132); simpa [q0, Nat.mul_comm] using this
    rw [hor] at h; exact h
  let r0 : Fin sz.Sq := ⟨min q0 (sz.Sq - 1), by omega⟩
  let r1 : Fin sz.Sq := ⟨min (q0 + 1) (sz.Sq - 1), by omega⟩
  have hoff0 := evW_mulWide_u32 (evW_min_u32 hq0 ht25 (by omega) (by omega)) (evW_const (4 : ℕ)) (by omega) (by decide)
  have hoff1 := evW_mulWide_u32 (evW_min_u32 hq1 ht25 (by omega) (by omega)) (evW_const (4 : ℕ)) (by omega) (by decide)
  have hks0 := evW_initCell_w32 (evW_add_64 (bas := .s) (evW_var (hE.hp16 hSqPos)) hoff0 (by have := (F.hks r0).1; dsimp only [r0] at this; omega)) (F.hks r0).2
  have hks1 := evW_initCell_w32 (evW_add_64 (bas := .s) (evW_var (hE.hp16 hSqPos)) hoff1 (by have := (F.hks r1).1; dsimp only [r1] at this; omega)) (F.hks r1).2
  have hke0 := evW_initCell_w32 (evW_add_64 (bas := .s) (evW_var (hE.hp24 hSqPos)) hoff0 (by have := (F.hke r0).1; dsimp only [r0] at this; omega)) (F.hke r0).2
  have hke1 := evW_initCell_w32 (evW_add_64 (bas := .s) (evW_var (hE.hp24 hSqPos)) hoff1 (by have := (F.hke r1).1; dsimp only [r1] at this; omega)) (F.hke r1).2
  obtain ⟨hks_le_ke, hke_le, hks0_le, hks1_le, hke0_le, hke1_le⟩ := mqaK_bounds F.hValid hSqPos cidX i
  have hq0_def : 2 * (cidX + i * 132) = q0 := rfl
  rw [hq0_def] at hks_le_ke hke_le hks0_le hks1_le hke0_le hke1_le
  have hm0 : inp.cu_seq_len_k_start r0 = mqaKsOf inp q0 := by simp [mqaKsOf, hSqPos, r0]
  have hm1 : inp.cu_seq_len_k_start r1 = mqaKsOf inp (q0 + 1) := by simp [mqaKsOf, hSqPos, r1]
  have he0 : inp.cu_seq_len_k_end r0 = mqaKeOf inp q0 := by simp [mqaKeOf, hSqPos, r0]
  have he1 : inp.cu_seq_len_k_end r1 = mqaKeOf inp (q0 + 1) := by simp [mqaKeOf, hSqPos, r1]
  rw [hm0] at hks0; rw [hm1] at hks1; rw [he0] at hke0; rw [he1] at hke1
  have hks := evW_min_u32 (evW_min_u32 hks0 (evW_var hE.hp4) (by omega) (by omega)) hks1 (by omega) (by omega)
  have hke := evW_max_u32 (evW_min_u32 hke0 (evW_var hE.hp4) (by omega) (by omega)) (evW_min_u32 hke1 (evW_var hE.hp4) (by omega) (by omega)) (by omega) (by omega)
  have hand := evW_and_b32 hks (evW_const (4294967292 : ℕ)) (by omega) (by decide)
  rw [nat_and_4294967292 _ (by omega)] at hand
  have hsub := evW_sub_32_mod (bas := .s) (evW_const 255) hand
  have hadd := evW_add_32_mod (bas := .s) hsub hke
  have hadd_eq : ((255 - (min (min (mqaKsOf inp q0) sz.Skv) (mqaKsOf inp (q0 + 1)) / 4 * 4 : ℕ) : ℤ) % 2 ^ 32 +
      (max (min (mqaKeOf inp q0) sz.Skv) (min (mqaKeOf inp (q0 + 1)) sz.Skv) : ℕ)) % 2 ^ 32 =
      ((255 + max (min (mqaKeOf inp q0) sz.Skv) (min (mqaKeOf inp (q0 + 1)) sz.Skv) -
        min (min (mqaKsOf inp q0) sz.Skv) (mqaKsOf inp (q0 + 1)) / 4 * 4 : ℕ) : ℤ) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; omega
  rw [hadd_eq] at hadd
  have hshr := evW_shr_u32 (s := 8) hadd (by omega) (by decide)
  simpa [mkKvTrips, mqaK, q0] using hshr

private theorem summary_carriedFolds_eq :
    summary.carriedFolds = [
      { site := 422, regClass := 3, regIdx := 1948, depth := 0, init := .const 0,
        update := .app2 (.ibin .add ⟨.s, .w32⟩) m_t30 m_t37 },
      { site := 118, regClass := 3, regIdx := 1952, depth := 0, init := .const 0,
        update := .app2 (.ibin .add ⟨.s, .w32⟩) m_t30 m_t146 }
    ] := rfl

theorem evalCarried_both {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3} {t : Nat}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (iters : List (Nat × Nat)) :
    let env := iterListEnv (rvThreadEnv rv L cid t) iters
    ∀ i ≤ mqaN sz.Sq cid.x,
      DlfSummary.evalCarried summary.carriedFolds env M₀ 422 3 1948 0 i =
        some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) ∧
      DlfSummary.evalCarried summary.carriedFolds env M₀ 118 3 1952 0 i =
        some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) := by
  intro env
  have hprefLt := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hstep422 : ∀ i ≤ mqaN sz.Sq cid.x,
      DlfSummary.stepSiteFolds
        (summary.carriedFolds.filter (·.site == 422)) env M₀ 422 0 i =
        [((3, 1948), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))] := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [summary_carriedFolds_eq]
      simp [DlfSummary.stepSiteFolds, DlfSummary.evalValWith, prefixSum]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [summary_carriedFolds_eq] at hprev ⊢
      simp only [List.filter, beq_self_eq_true, show (118 == 422) = false by decide, ↓reduceIte,
        DlfSummary.stepSiteFolds, List.map_cons, List.map_nil] at hprev ⊢
      rw [hprev]
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      let envF : Var → Option (Val 𝕜) := fun v =>
        if v == .iter 0 then some (.int i) else (if v == .tid then some (.int 0) else env v)
      have hEB : EnvBase L sz cid.x envF := by
        have hb := envBase_rv (rv := rv) (cid := cid) (t := t) F iters
        refine ⟨?_, ?_, fun hSq => ?_, fun hSq => ?_, ?_⟩ <;> simp [envF, env, hb.hp0, hb.hp4, hb.hp16, hb.hp24, hb.hcx, *]
      have ht30 := evW_mkKvTrips (onC := fun s c idx _ zb =>
          if s == 422 && zb == (i : ℤ) then (([((3, 1948), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))]).lookup (c, idx)).join else none)
        (allowR := false) F hEB hSafe hcid (by omega) (show envF (.iter 0) = some (.int i) by simp [envF])
      have hcprev : DlfSummary.evalValWith
          (fun s c idx _ zb =>
            if s == 422 && zb == (i : ℤ) then (([((3, 1948), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))]).lookup (c, idx)).join else none)
          false envF M₀ m_t37 = some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) := by
        simp [m_t37, DlfSummary.evalValWith, envF]
      have hsumLt : mqaK inp cid.x i + prefixSum (mqaK inp cid.x) i < 2 ^ 32 := by
        have hle := prefixSum_mono (mqaK inp cid.x) hi
        simp only [prefixSum] at hle; omega
      have hadd := evW_add_32 (bas := .s) ht30 hcprev hsumLt
      rw [Nat.add_comm] at hadd
      exact hadd
  have hstep118 : ∀ i ≤ mqaN sz.Sq cid.x,
      DlfSummary.stepSiteFolds
        (summary.carriedFolds.filter (·.site == 118)) env M₀ 118 0 i =
        [((3, 1952), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))] := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [summary_carriedFolds_eq]
      simp [DlfSummary.stepSiteFolds, DlfSummary.evalValWith, prefixSum]
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      rw [summary_carriedFolds_eq] at hprev ⊢
      simp only [List.filter, beq_self_eq_true, show (422 == 118) = false by decide, ↓reduceIte,
        DlfSummary.stepSiteFolds, List.map_cons, List.map_nil] at hprev ⊢
      rw [hprev]
      simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      let envF : Var → Option (Val 𝕜) := fun v =>
        if v == .iter 0 then some (.int i) else (if v == .tid then some (.int 0) else env v)
      have hEB : EnvBase L sz cid.x envF := by
        have hb := envBase_rv (rv := rv) (cid := cid) (t := t) F iters
        refine ⟨?_, ?_, fun hSq => ?_, fun hSq => ?_, ?_⟩ <;> simp [envF, env, hb.hp0, hb.hp4, hb.hp16, hb.hp24, hb.hcx, *]
      have ht30 := evW_mkKvTrips (onC := fun s c idx _ zb =>
          if s == 118 && zb == (i : ℤ) then (([((3, 1952), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))]).lookup (c, idx)).join else none)
        (allowR := false) F hEB hSafe hcid (by omega) (show envF (.iter 0) = some (.int i) by simp [envF])
      have hcprev : DlfSummary.evalValWith
          (fun s c idx _ zb =>
            if s == 118 && zb == (i : ℤ) then (([((3, 1952), some (.int (prefixSum (mqaK inp cid.x) i : ℤ)))]).lookup (c, idx)).join else none)
          false envF M₀ m_t146 = some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) := by
        simp [m_t146, DlfSummary.evalValWith, envF]
      have hsumLt : mqaK inp cid.x i + prefixSum (mqaK inp cid.x) i < 2 ^ 32 := by
        have hle := prefixSum_mono (mqaK inp cid.x) hi
        simp only [prefixSum] at hle; omega
      have hadd := evW_add_32 (bas := .s) ht30 hcprev hsumLt
      rw [Nat.add_comm] at hadd
      exact hadd
  intro i hi
  constructor
  · unfold DlfSummary.evalCarried
    simp only [show ¬((i : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    have hne : (summary.carriedFolds.filter (·.site == 422)).isEmpty = false := by
      rw [summary_carriedFolds_eq]; decide
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hstep422 i hi]; rfl
  · unfold DlfSummary.evalCarried
    simp only [show ¬((i : ℤ) < 0) by omega, ↓reduceIte, Int.toNat_natCast]
    have hne : (summary.carriedFolds.filter (·.site == 118)).isEmpty = false := by
      rw [summary_carriedFolds_eq]; decide
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hstep118 i hi]; rfl

theorem evW_t107_t108_t109 {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3} {t i k : Nat}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (hi : i < mqaN sz.Sq cid.x) (hk : k < mqaK inp cid.x i) :
    let env := iterListEnv (rvThreadEnv rv L cid t) [(1, k), (0, i)]
    let onC := DlfSummary.evalCarried summary.carriedFolds env M₀
    DlfSummary.evalValWith onC true env M₀ m_t108 = some (.int ((prefixSum (mqaK inp cid.x) i + k : ℕ) : ℤ)) ∧
    DlfSummary.evalValWith onC true env M₀ m_t109 = some (.int ((prefixSum (mqaK inp cid.x) i + k : ℕ) : ℤ)) := by
  intro env onC
  have hprefLt := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hSkvLt : sz.Skv < 2 ^ 31 := hSafe.2.2
  have hKiLt : ∀ j, mqaK inp cid.x j < 2 ^ 31 := fun j => by
    have := mqaK_le F.hValid cid.x j; omega
  have hfold : ∀ m ≤ i,
      (List.range m).foldl (init := some (0 : ℤ)) (fun acc j => do
        let s ← acc
        let envJ := fun v => if v == .bound 900000 then some (.int (0 + (j : ℤ))) else env v
        match DlfSummary.evalValWith onC true envJ M₀ (.app3 .selp m_t52 m_t65 (.const 0)) with
        | some (.int v) => some (s + v)
        | _ => none) = some (prefixSum (mqaK inp cid.x) m : ℤ) := by
    intro m
    induction m with
    | zero => intro _; simp [prefixSum]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, Option.bind_some]
      let envJ := fun v => if v == .bound 900000 then some (.int (0 + (m : ℤ))) else env v
      have hEB : EnvBase L sz cid.x envJ := by
        have hb := envBase_rv (rv := rv) (cid := cid) (t := t) F [(1, k), (0, i)]
        refine ⟨?_, ?_, fun hSq => ?_, fun hSq => ?_, ?_⟩ <;> simp [envJ, env, hb.hp0, hb.hp4, hb.hp16, hb.hp24, hb.hcx, *]
      have ht51 := evW_mkKvTrips (onC := onC) (allowR := true) F hEB hSafe hcid (by omega)
        (show envJ (.bound 900000) = some (.int m) by simp [envJ])
      have ht52 : DlfSummary.evalValWith onC true envJ M₀ m_t52 =
          some (.int (if mqaK inp cid.x m ≠ 0 then 1 else 0)) := by
        unfold m_t52
        have h := evW_pnot (evW_setp_eq (w := .w32) ht51 (evW_const (0 : ℕ)) (hKiLt m) (by decide))
        exact h
      have hsel : DlfSummary.evalValWith onC true envJ M₀ (.app3 .selp m_t52 m_t65 (.const 0)) =
          some (.int (mqaK inp cid.x m : ℤ)) := by
        simp only [DlfSummary.evalValWith, Option.bind_eq_bind, ht52, Option.bind_some]
        by_cases hKm : mqaK inp cid.x m = 0
        · simp [hKm]
        · simp only [hKm, ne_eq, not_false_eq_true, ↓reduceIte]
          have hcvt := evW_cvt_u32_u64 ht51 (by have := hKiLt m; omega)
          have hsub : DlfSummary.evalValWith onC true envJ M₀
              (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) m_t51) (.const 1)) =
              some (.int ((mqaK inp cid.x m - 1 : ℕ) : ℤ)) := by
            unfold m_t51
            rw [evW_sub_64_mod (bas := .s) hcvt (evW_const 1)]; congr 2; have := hKiLt m; omega
          have hmax := evW_max_s64_signed (evW_const 0) hsub (by decide) (by decide) (by omega) (by have := hKiLt m; omega)
          have hmeq : max (0 : ℤ) ((mqaK inp cid.x m - 1 : ℕ) : ℤ) % 2 ^ 64 = ((mqaK inp cid.x m - 1 : ℕ) : ℤ) := by
            have := hKiLt m; omega
          rw [hmeq] at hmax
          have hadd := evW_add_64 (bas := .s) hmax (evW_const (1 : ℕ)) (by have := hKiLt m; omega)
          have hKm1 : mqaK inp cid.x m - 1 + 1 = mqaK inp cid.x m := by omega
          rw [hKm1] at hadd
          exact hadd
      change (match DlfSummary.evalValWith onC true envJ M₀ (.app3 .selp m_t52 m_t65 (.const 0)) with
        | some (.int v) => some ((prefixSum (mqaK inp cid.x) m : ℤ) + v)
        | _ => none) = _
      rw [hsel]; simp [prefixSum]
  have hev0 : env (.iter 0) = some (.int i) := by simp [env, iterListEnv, List.lookup]
  have hev1 : env (.iter 1) = some (.int k) := by simp [env, iterListEnv, List.lookup]
  have ht107 : DlfSummary.evalValWith onC true env M₀ m_t107 =
      some (.int (prefixSum (mqaK inp cid.x) i : ℤ)) := by
    unfold m_t107
    rw [DlfSummary.evalValWith]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, show DlfSummary.evalValWith onC true env M₀ (.const 0) = some (.int 0) from rfl,
      evW_var hev0]
    by_cases hi0 : i = 0
    · subst hi0; simp [prefixSum]
    · simp only [show ¬((i : ℤ) ≤ 0) by omega, ↓reduceIte, sub_zero, Int.toNat_natCast]
      exact congrArg (Option.map Val.int) (hfold i (Nat.le_refl _))
  have hiLt63 : i < 2 ^ 63 := by
    have : mqaN sz.Sq cid.x ≤ ((sz.Sq + 1) / 2 + 131) / 132 := by unfold mqaN; split_ifs <;> omega
    have := hSafe.2.1; omega
  have ht11 : DlfSummary.evalValWith onC true env M₀ m_t11 = some (.int 1) := by
    unfold m_t11
    have h := evW_setp_le_s64 (onC := onC) (allowR := true) (M₀ := M₀) (evW_const (0 : ℕ))
      (evW_var hev0) (by decide) hiLt63
    simpa using h
  have hiter1 : DlfSummary.evalValWith onC true env M₀ (.var (.iter 1)) = some (.int k) := evW_var hev1
  have hsel1 : DlfSummary.evalValWith onC true env M₀ (.app3 .selp m_t11 (.var (.iter 1)) (.const 0)) = some (.int k) := by
    rw [DlfSummary.evalValWith]; simp [ht11, hiter1]
  have ht108 : DlfSummary.evalValWith onC true env M₀ m_t108 = some (.int ((prefixSum (mqaK inp cid.x) i + k : ℕ) : ℤ)) := by
    unfold m_t108
    simpa [Nat.cast_add] using evW_zadd ht107 hsel1
  have hsel2 : DlfSummary.evalValWith onC true env M₀
      (.app3 .selp m_t11 (.app2 (.zbin .add .int) (.var (.iter 1)) (.const 1)) (.const 0)) =
      some (.int ((k + 1 : ℕ) : ℤ)) := by
    have hadd1 := evW_zadd hiter1 (evW_const 1)
    rw [DlfSummary.evalValWith]; simp [ht11, hadd1]
  have ht109 : DlfSummary.evalValWith onC true env M₀ m_t109 = some (.int ((prefixSum (mqaK inp cid.x) i + k : ℕ) : ℤ)) := by
    unfold m_t109
    have hadd := evW_zadd ht107 hsel2
    rw [evW_sub_64_mod (bas := .s) hadd (evW_const 1)]
    congr 2
    have hgk := prefixSum_add_lt hi hk
    omega
  exact ⟨ht108, ht109⟩

/-! ## 6. Parametric Item Templates & `evalItemsExtRV` Exact Program Match -/

private def rawActProj : SyncAct × ℤ × Bool → List SyncAct
  | (act, _, false) => [act]
  | (.contrib o a, _, true) => [.contrib o a, .waitRound o]
  | (_, _, true) => []

private theorem numberRawActs_foldl_proj (raw : List (SyncAct × ℤ × Bool))
    (acc : List (SyncAct × ℤ)) (cnts : List (Nat × Nat)) :
    (raw.foldl (init := (acc, cnts)) fun (acc, cnts) (act, fixedNum, isSym) =>
      if !isSym then
        (acc ++ [(act, fixedNum)], cnts)
      else
        match act with
        | .contrib o a =>
          let r := (cnts.lookup o).getD 0
          let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
          (acc ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cnts')
        | _ => (acc, cnts)).1.map (·.1) =
    acc.map (·.1) ++ raw.flatMap rawActProj := by
  induction raw generalizing acc cnts with
  | nil => simp
  | cons x rest ih =>
    rcases x with ⟨act, fixedNum, isSym⟩
    cases isSym
    · simp only [List.foldl_cons, Bool.not_false, ↓reduceIte, ih, List.map_append, List.map_cons,
        List.map_nil, List.flatMap_cons, rawActProj, List.append_assoc]
    · cases act with
      | contrib o a =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih,
          List.map_append, List.map_cons, List.map_nil, List.flatMap_cons, rawActProj, List.append_assoc]
      | waitParity o p =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih,
          List.flatMap_cons, rawActProj, List.nil_append]
      | waitRound o =>
        simp only [List.foldl_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih,
          List.flatMap_cons, rawActProj, List.nil_append]

private theorem numberRawActs_map_fst (raw : List (SyncAct × ℤ × Bool)) :
    (DlfSummary.numberRawActs raw).1.map (·.1) = raw.flatMap rawActProj := by
  unfold DlfSummary.numberRawActs
  exact (numberRawActs_foldl_proj raw [] []).trans (List.nil_append _)

private theorem numberRawActs_cnts_mod5_4 (raw : List (SyncAct × ℤ × Bool))
    (h : ∀ x ∈ raw, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) :
    ∀ p ∈ (DlfSummary.numberRawActs raw).2, p.1 % 5 = 4 := by
  have hgen : ∀ (raw : List (SyncAct × ℤ × Bool)) (acc : List (SyncAct × ℤ)) (cnts : List (Nat × Nat)),
      (∀ p ∈ cnts, p.1 % 5 = 4) →
      (∀ x ∈ raw, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) →
      ∀ p ∈ (raw.foldl (init := (acc, cnts)) fun (acc, cnts) (act, fixedNum, isSym) =>
        if !isSym then (acc ++ [(act, fixedNum)], cnts)
        else match act with
          | .contrib o a =>
            let r := (cnts.lookup o).getD 0
            let cnts' := (o, r + 1) :: cnts.filter (·.1 != o)
            (acc ++ [(.contrib o a, (r : ℤ)), (.waitRound o, (r : ℤ))], cnts')
          | _ => (acc, cnts)).2, p.1 % 5 = 4 := by
    intro raw
    induction raw with
    | nil => intro acc cnts hc _ p hp; exact hc p hp
    | cons x rest ih =>
      intro acc cnts hc hx
      rcases x with ⟨act, fixedNum, isSym⟩
      have hrest : ∀ y ∈ rest, y.2.2 = true → ∃ o a, y.1 = .contrib o a ∧ o % 5 = 4 :=
        fun y hy => hx y (List.mem_cons_of_mem _ hy)
      cases isSym
      · exact ih _ cnts hc hrest
      · obtain ⟨o, a, hact, ho4⟩ := hx (act, fixedNum, true) (List.mem_cons_self ..) rfl
        subst hact
        apply ih _ _ _ hrest
        intro p hp
        simp only [List.mem_cons, List.mem_filter] at hp
        rcases hp with rfl | ⟨hp', _⟩
        · exact ho4
        · exact hc p hp'
  exact hgen raw [] [] (fun _ h => nomatch h) h

private theorem foldl_pair_append_eq_flatMap {α β γ : Type} (xs : List α)
    (f : α → List β × List γ) (a0 : List β) (c0 : List γ) :
    xs.foldl (init := (a0, c0)) (fun (a, c) k => let (bA, bC) := f k; (a ++ bA, c ++ bC)) =
      (a0 ++ xs.flatMap (fun k => (f k).1), c0 ++ xs.flatMap (fun k => (f k).2)) := by
  induction xs generalizing a0 c0 with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih (a0 ++ (f x).1) (c0 ++ (f x).2)]
    simp [List.append_assoc]

theorem evalIntExt_of_evW {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {t : SymTerm} {z : ℤ}
    (h : DlfSummary.evalValWith (DlfSummary.evalCarried summary.carriedFolds env M₀) true env M₀ t = some (.int z)) :
    DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ t = some z := by
  have he : summary.carriedFolds.isEmpty = false := rfl
  have hr : summary.hasIntReduce = true := rfl
  simp only [DlfSummary.evalIntExt, DlfSummary.evalValExt, he, hr, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, h]

theorem evalIntExt_tmapBytes {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜} {cid : Dim3}
    {t off : ℕ} {iters : List (ℕ × ℕ)} {m : TensorMap} {bytes : ℤ}
    (hm : L.tmaps off = some m)
    (hb : ((m.box.foldl (· * ·) 1 * m.elem.bytes : ℕ) : ℤ) = bytes) :
    DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv (rvThreadEnv rv L cid t) iters) M₀ (.var (.tmapBytes off)) = some bytes := by
  apply evalIntExt_of_evW
  simp only [DlfSummary.evalValWith, iterListEnv, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal,
    threadEnv, hm, Option.map_some, Option.some.injEq, Val.int.injEq, hb]

private theorem flatMap_flatMap_eq {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap (fun x => (f x).flatMap g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {k : α} {v : β}, l.lookup k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (a, b) :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hka : (k == a)
    · rw [hka] at h; exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)
    · rw [hka] at h
      have h1 : k = a := beq_iff_eq.mp hka
      have h2 : b = v := Option.some.inj h
      subst h1; subst h2; exact List.mem_cons_self ..

theorem iterListEnv_nil (env : Var → Option (Val 𝕜)) : iterListEnv env [] = env := by
  funext v; cases v <;> rfl

theorem ifwb_0 : isFullWarpBarrier 0 4294967295 = true := rfl
theorem ifwb_1 : isFullWarpBarrier 1 4294967295 = true := rfl
theorem ifwb_9 : isFullWarpBarrier 9 4294967295 = true := rfl
theorem ifwb_10 : isFullWarpBarrier 10 4294967295 = true := rfl
theorem ifwb_11 : isFullWarpBarrier 11 4294967295 = false := rfl

/-- Parametric math-group items template (existentially abstracting unused `numTerm`s & `tripsHold`s). -/
def mathItemsT (wg : Nat)
    (th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2 : SymTerm) :
    List SyncItemSummary := [
  .op 32 0 (.const 1) (.warpCollective 10 4294967295) (.const 0),
  .op 71 1 (.const 1) (.barSyncAt 0 640) (.const 0),
  .op 404 2 (.const 1) (.warpCollective 0 4294967295) (.const 0),
  .loop 0 422 3 m_t1 m_t4 th0 [
    .op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
    .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
    .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2,
    .loop 1 569 3 m_t31 m_t35 th1 [
      .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
      .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
      .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
      .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
      .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
      .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
      .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
      .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
      .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
      .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
      .op 648 10 (.const 1) (.wgIssue wg) m_t108,
      .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
      .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
      .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
      .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
      .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
      .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
      .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
      .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
      .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
      .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
      .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
      .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
      .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
      .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
      .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
    ],
    .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
    .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
    .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2
  ]
]

/-- One 12-op TMA KV-stage block (wait on KVEmpty, TMA load KV + KVScales, arrive on KVFull). -/
def tmaKvBlockT (sW sA sB sArr p0 : Nat) (g0 g1 g2 par slA slB : SymTerm)
    (w0 w1 w2 a0 a1 a2 : SymTerm) : List SyncItemSummary := [
  .op sW (p0 + 0) g0 (.mbarWaitParity 152136 par) w0,
  .op sW (p0 + 1) g1 (.mbarWaitParity 152144 par) w1,
  .op sW (p0 + 2) g2 (.mbarWaitParity 152152 par) w2,
  .op sA (p0 + 3) g0 (.tmaLoadAt 152112 slA (.var (.tmapBytes 192))) a0,
  .op sA (p0 + 4) g1 (.tmaLoadAt 152120 slA (.var (.tmapBytes 192))) a1,
  .op sA (p0 + 5) g2 (.tmaLoadAt 152128 slA (.var (.tmapBytes 192))) a2,
  .op sB (p0 + 6) g0 (.tmaLoadAt 152112 slB (.var (.tmapBytes 320))) a0,
  .op sB (p0 + 7) g1 (.tmaLoadAt 152120 slB (.var (.tmapBytes 320))) a1,
  .op sB (p0 + 8) g2 (.tmaLoadAt 152128 slB (.var (.tmapBytes 320))) a2,
  .op sArr (p0 + 9) g0 (.mbarArrive 152112 (.const 1) (.const 33792)) a0,
  .op sArr (p0 + 10) g1 (.mbarArrive 152120 (.const 1) (.const 33792)) a1,
  .op sArr (p0 + 11) g2 (.mbarArrive 152128 (.const 1) (.const 33792)) a2
]

private theorem eval_tmaKvBlockT {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {sW sA sB sArr p0 : Nat} {g0 g1 g2 par slA slB w0 w1 w2 a0 a1 a2 : SymTerm}
    {act : Bool} {s parV slAV slBV : Nat}
    (hs : s < 3) (hparV : parV < 2)
    (hg0 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ g0 =
      some (if act && decide (s = 0) then 1 else 0))
    (hg1 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ g1 =
      some (if act && decide (s = 1) then 1 else 0))
    (hg2 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ g2 =
      some (if act && decide (s = 2) then 1 else 0))
    (hpar : act = true → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ par = some (parV : ℤ))
    (hslA : act = true → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ slA = some (slAV : ℤ))
    (hslB : act = true → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ slB = some (slBV : ℤ))
    (h192 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.var (.tmapBytes 192)) = some 32768)
    (h320 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.var (.tmapBytes 320)) = some 1024)
    (tid : Nat) (iters : List (Nat × Nat)) {env0 : Var → Option (Val 𝕜)}
    (henv : iterListEnv env0 iters = env) :
    let r := evalItemsExtRV summary.carriedFolds summary.hasIntReduce tid env0 M₀ iters
      (tmaKvBlockT sW sA sB sArr p0 g0 g1 g2 par slA slB w0 w1 w2 a0 a1 a2)
    r.1.flatMap rawActProj =
      (if act then
        [.waitParity (oKVEmpty s) parV, .contrib (oCopySlot slAV) 1,
         .contrib (oCopySlot slBV) 1, .contrib (oKVFull s) 1]
       else []) ∧
    r.2.map (fun cp => cp.map (·.1)) =
      (if act then
        [[.waitParity (oCopySlot slAV) 0, .contrib (oKVFull s) 32768],
         [.waitParity (oCopySlot slBV) 0, .contrib (oKVFull s) 1024]]
       else []) := by
  cases act
  · simp [tmaKvBlockT, evalItemsExtRV, henv, hg0, hg1, hg2, rawActProj]
  · have hpm : ((parV : ℤ) % 2).toNat = parV := by omega
    have ep := hpar rfl; have ea := hslA rfl; have eb := hslB rfl
    have ec1 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.const 1) = some 1 :=
      evalIntExt_of_evW rfl
    have hsCases : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases hsCases with rfl | rfl | rfl <;>
      simp [tmaKvBlockT, evalItemsExtRV, henv, hg0, hg1, hg2, ep, ea, eb, ec1, h192, h320,
        hpm, rawActProj, oKVEmpty, oKVFull, oCopySlot]

def tmaLeaderItemsT (th0 th1 : SymTerm)
    (nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2 : SymTerm)
    (u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 : SymTerm)
    (u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 : SymTerm)
    (u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 : SymTerm)
    (u3w0 u3w1 u3w2 u3a0 u3a1 u3a2 : SymTerm)
    (r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 : SymTerm)
    (r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 : SymTerm)
    (r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 : SymTerm) : List SyncItemSummary := [
  .op 19 0 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 32 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
  .op 37 2 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 71 15 (.const 1) (.barSyncAt 0 640) (.const 0),
  .op 83 16 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 95 17 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 97280) (.var .tid)) (.var (.tmapBytes 64))) (.const 0),
  .op 99 18 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 101376) (.var .tid)) (.var (.tmapBytes 448))) (.const 0),
  .op 101 19 m_t1 (.mbarArrive 152064 (.const 1) (.const 16896)) (.const 0),
  .op 103 20 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .loop 0 118 21 m_t1 m_t4 th0 ([
    .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
    .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
    .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
    .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
    .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
    .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
    .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
    .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
    .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
    .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
    .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
    .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
    .loop 1 185 12 m_t139 m_t143 th1 (
      tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
      tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
      tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
      tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
  ] ++
    tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
    tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
    tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)
]

def tma0FollowItemsT : List SyncItemSummary := [
  .op 19 0 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 32 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
  .op 37 2 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 71 3 (.const 1) (.barSyncAt 0 640) (.const 0),
  .op 83 4 (.const 1) (.warpCollective 9 4294967295) (.const 0),
  .op 103 5 (.const 1) (.warpCollective 9 4294967295) (.const 0)
]

def tmaOtherItemsT : List SyncItemSummary := [
  .op 32 0 (.const 1) (.warpCollective 10 4294967295) (.const 0),
  .op 71 1 (.const 1) (.barSyncAt 0 640) (.const 0)
]

theorem group_items_match (gIdx : Nat) (hg : gIdx < 7) :
    match gIdx with
    | 0 => ∃ th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2,
        (summary.groups[0]'(by decide)).items = mathItemsT 0 th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
    | 1 => ∃ th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2,
        (summary.groups[1]'(by decide)).items = mathItemsT 1 th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
    | 2 => ∃ th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2,
        (summary.groups[2]'(by decide)).items = mathItemsT 2 th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
    | 3 => ∃ th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2,
        (summary.groups[3]'(by decide)).items = mathItemsT 3 th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
    | 4 => ∃ th0 th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
        u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
        u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
        r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
        r2w0 r2w1 r2w2 r2a0 r2a1 r2a2,
        (summary.groups[4]'(by decide)).items = tmaLeaderItemsT th0 th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
          u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
          u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
          r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
          r2w0 r2w1 r2w2 r2a0 r2a1 r2a2
    | 5 => (summary.groups[5]'(by decide)).items = tma0FollowItemsT
    | _ => (summary.groups[6]'(by decide)).items = tmaOtherItemsT := by
  interval_cases gIdx
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · rfl
  · rfl

theorem summary_groups_find (t : Nat) (ht : t < 640) :
    summary.groups.find? (fun g => g.threads.contains t) =
      some (summary.groups[
        if t < 128 then 0
        else if t < 256 then 1
        else if t < 384 then 2
        else if t < 512 then 3
        else if t = 512 then 4
        else if t < 544 then 5
        else 6]'(by split_ifs <;> decide)) := by
  have hdec : ∀ k : Fin 640,
      summary.groups.find? (fun g => g.threads.contains k.val) =
        some (summary.groups[
          if k.val < 128 then 0
          else if k.val < 256 then 1
          else if k.val < 384 then 2
          else if k.val < 512 then 3
          else if k.val = 512 then 4
          else if k.val < 544 then 5
          else 6]'(by split_ifs <;> decide)) := by
    intro k
    have hg0 : (summary.groups[0]'(by decide)).threads = List.range 128 := by decide
    have hg1 : (summary.groups[1]'(by decide)).threads = (List.range 128).map (· + 128) := by decide
    have hg2 : (summary.groups[2]'(by decide)).threads = (List.range 128).map (· + 256) := by decide
    have hg3 : (summary.groups[3]'(by decide)).threads = (List.range 128).map (· + 384) := by decide
    have hg4 : (summary.groups[4]'(by decide)).threads = [512] := by decide
    have hg5 : (summary.groups[5]'(by decide)).threads = (List.range 31).map (· + 513) := by decide
    have hg6 : (summary.groups[6]'(by decide)).threads = (List.range 96).map (· + 544) := by decide
    have hlist : summary.groups =
        [summary.groups[0]'(by decide), summary.groups[1]'(by decide), summary.groups[2]'(by decide),
         summary.groups[3]'(by decide), summary.groups[4]'(by decide), summary.groups[5]'(by decide),
         summary.groups[6]'(by decide)] := rfl
    have hc : ∀ (a len : Nat), ((List.range len).map (· + a)).contains k.val = decide (a ≤ k.val ∧ k.val < a + len) := by
      intro a len
      rw [Bool.eq_iff_iff]; simp only [List.contains_iff_mem, List.mem_map, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨j, hj, heq⟩; omega
      · intro ⟨h1, h2⟩; exact ⟨k.val - a, by omega, by omega⟩
    have hc0 : (List.range 128).contains k.val = decide (k.val < 128) := by
      rw [Bool.eq_iff_iff]; simp [List.contains_iff_mem]
    conv_lhs => rw [hlist]
    simp only [List.find?_cons, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hc0, hc]
    have hlt := k.isLt
    by_cases h1 : k.val < 128
    · simp [h1]
    · by_cases h2 : k.val < 256
      · simp [h1, h2, show 128 ≤ k.val by omega]
      · by_cases h3 : k.val < 384
        · simp [h1, h2, h3, show 256 ≤ k.val by omega, show ¬(k.val < 256) by omega]
        · by_cases h4 : k.val < 512
          · simp [h1, h2, h3, h4, show 384 ≤ k.val by omega, show ¬(k.val < 384) by omega]
          · by_cases h5 : k.val = 512
            · simp [h1, h2, h3, h4, h5]
            · by_cases h6 : k.val < 544
              · simp [h1, h2, h3, h4, h5, h6, show 513 ≤ k.val by omega, show ¬(k.val = 512) by omega]
              · simp [h1, h2, h3, h4, h5, h6, show 544 ≤ k.val by omega, show k.val < 640 by omega]
  exact hdec ⟨t, ht⟩

theorem evalItemsExtRV_cons (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (iters : List (Nat × Nat))
    (x : SyncItemSummary) (rest : List SyncItemSummary) :
    evalItemsExtRV folds hasRed tid env M₀ iters (x :: rest) =
      let r1 := evalItemsExtRV folds hasRed tid env M₀ iters [x]
      let r2 := evalItemsExtRV folds hasRed tid env M₀ iters rest
      (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  cases x <;> simp only [evalItemsExtRV, List.append_nil]

theorem evalItemsExtRV_append (folds : List CarriedFoldSpec) (hasRed : Bool)
    (tid : Nat) (env : Var → Option (Val 𝕜)) (M₀ : Mem 𝕜) (iters : List (Nat × Nat))
    (xs ys : List SyncItemSummary) :
    evalItemsExtRV folds hasRed tid env M₀ iters (xs ++ ys) =
      let r1 := evalItemsExtRV folds hasRed tid env M₀ iters xs
      let r2 := evalItemsExtRV folds hasRed tid env M₀ iters ys
      (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  induction xs with
  | nil => simp [evalItemsExtRV]
  | cons x rest ih =>
    rw [List.cons_append, evalItemsExtRV_cons _ _ _ _ _ _ x (rest ++ ys),
        evalItemsExtRV_cons _ _ _ _ _ _ x rest, ih]
    simp only [List.append_assoc]

private theorem evalMathThreadRV_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (t wg : Nat) (hwg : wg = t / 128) (ht512 : t < 512)
    (th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2 : SymTerm) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let env := rvThreadEnv rv L cid t
    let r := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ []
      (mathItemsT wg th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2)
    (DlfSummary.numberRawActs r.1).1.map (·.1) = (mathProg N K wg (t / 32)).map (·.1) ∧
    r.2.map (fun cp => cp.map (·.1)) = [] ∧
    (t = 0 → ∀ p ∈ (DlfSummary.numberRawActs r.1).2, p.1 % 5 = 4) := by
  dsimp only
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt31 : ∀ i, K i < 2 ^ 31 := fun i => by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have hNLt : N < 2 ^ 25 := by unfold N mqaN; split_ifs <;> omega
  set env := rvThreadEnv rv L cid t
  have ec1_0 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.const 1) = some 1 :=
    evalIntExt_of_evW rfl
  have e014 := evW_t0_t1_t4 (onC := DlfSummary.evalCarried summary.carriedFolds env M₀) (allowR := true) (M₀ := M₀)
    (by simpa [iterListEnv_nil] using envBase_rv (rv := rv) (cid := cid) (t := t) F []) hSafe hcid
  have et1 := evalIntExt_of_evW e014.2.1
  have et4 : 0 < N → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ m_t4 = some (N : ℤ) :=
    fun h => evalIntExt_of_evW (e014.2.2 h)
  rw [numberRawActs_map_fst]
  -- Outer loop body evaluation
  have houter : ∀ i ∈ List.range N,
      let rO := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, i)]
        [.op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
         .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
         .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2,
         .loop 1 569 3 m_t31 m_t35 th1 [
           .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
           .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
           .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
           .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
           .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
           .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
           .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 648 10 (.const 1) (.wgIssue wg) m_t108,
           .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
           .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
           .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
           .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
           .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
           .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
         ],
         .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
         .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
         .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2]
      rO.1.flatMap rawActProj = (mathOuter K wg (t / 32) i).map (·.1) ∧
      rO.2 = [] ∧
      (∀ x ∈ rO.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
    intro i hiR
    have hiN : i < N := List.mem_range.mp hiR
    set envI := iterListEnv env [(0, i)]
    set onCI := DlfSummary.evalCarried summary.carriedFolds envI M₀
    have hiterI : DlfSummary.evalValWith onCI true envI M₀ (.var (.iter 0)) = some (.int i) := by
      simp [DlfSummary.evalValWith, envI, iterListEnv]
    have ht6 : DlfSummary.evalValWith onCI true envI M₀ m_t6 = some (.int i) := by
      simpa [m_t6, Nat.mul_one] using evW_mulLo_32 (bas := .s) (y := 1) hiterI (evW_const 1) (by omega)
    have ⟨ht7, ht8⟩ := evW_fastDiv3_cvt ht6 (by omega)
    have et9 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t9 =
        some (if i % 3 * 8 = 0 then 1 else 0) :=
      evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht8 (evW_const 0) (by omega) (by decide))
    have et17 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t17 =
        some (if i % 3 * 8 = 8 then 1 else 0) :=
      evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht8 (evW_const 8) (by omega) (by decide))
    have et20 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t20 =
        some (if i % 3 * 8 = 16 then 1 else 0) :=
      evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht8 (evW_const 16) (by omega) (by decide))
    have et10 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t10 =
        some (parNat ((i / 3 : ℕ) : ℤ) : ℤ) :=
      evalIntExt_of_evW (evW_and1_u32 ht7 (by omega))
    have ht30 : DlfSummary.evalValWith onCI true envI M₀ m_t30 = some (.int (K i : ℤ)) :=
      evW_mkKvTrips (onC := onCI) (allowR := true) F (envBase_rv F [(0, i)]) hSafe hcid hiN
        (show envI (.iter 0) = some (.int i) by simp [envI, iterListEnv])
    have et31 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t31 =
        some (if K i ≠ 0 then 1 else 0) :=
      evalIntExt_of_evW (evW_pnot (evW_setp_eq_s32 (y := 0) ht30 (evW_const 0) (hK_lt31 i) (by decide)))
    have et35 : K i ≠ 0 → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t35 = some (K i : ℤ) := by
      intro hne
      apply evalIntExt_of_evW
      unfold m_t35 m_t34 m_t33 m_t32
      have hcvt := evW_cvt_u32_u64 ht30 (by have := hK_lt31 i; omega)
      have hsub : DlfSummary.evalValWith onCI true envI M₀ (.app2 (.ibin .sub ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) m_t30) (.const 1)) =
          some (.int ((K i - 1 : ℕ) : ℤ)) := by
        rw [evW_sub_64_mod (bas := .s) hcvt (evW_const 1)]; exact congrArg (fun z => some (Val.int z)) (by have := hK_lt31 i; omega)
      have hmax := evW_max_s64_signed (evW_const 0) hsub (by decide) (by decide) (by omega) (by have := hK_lt31 i; omega)
      have hmeq : max (0 : ℤ) ((K i - 1 : ℕ) : ℤ) % 2 ^ 64 = ((K i - 1 : ℕ) : ℤ) := by have := hK_lt31 i; omega
      rw [hmeq] at hmax
      have hadd := evW_add_64 (bas := .s) (y := 1) hmax (evW_const 1) (by have := hK_lt31 i; omega)
      have hK1 : K i - 1 + 1 = K i := by omega
      rw [hK1] at hadd; exact hadd
    -- Inner loop body
    have hinner : ∀ k ∈ List.range (K i),
        let rI := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(1, k), (0, i)]
          [.op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
           .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
           .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
           .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
           .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
           .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
           .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 648 10 (.const 1) (.wgIssue wg) m_t108,
           .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
           .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
           .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
           .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
           .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
           .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)]
        rI.1.flatMap rawActProj = (mathInner K wg (t / 32) i k).map (·.1) ∧
        rI.2 = [] ∧
        (∀ x ∈ rI.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
      intro k hkR
      have hkK : k < K i := List.mem_range.mp hkR
      set envIK := iterListEnv env [(1, k), (0, i)]
      set onCIK := DlfSummary.evalCarried summary.carriedFolds envIK M₀
      have hgLt : prefixSum K i + k < 4294967296 := Nat.lt_trans (prefixSum_add_lt hiN hkK) hprefLt
      have hc422 : DlfSummary.evalValWith onCIK true envIK M₀ m_t37 = some (.int (prefixSum K i : ℤ)) := by
        unfold m_t37
        simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
          show envIK (.iter 0) = some (.int i) by simp [envIK, iterListEnv, List.lookup], Option.bind_some]
        exact (evalCarried_both F hSafe hcid [(1, k), (0, i)] i (Nat.le_of_lt hiN)).1
      have hiter1 : DlfSummary.evalValWith onCIK true envIK M₀ (.var (.iter 1)) = some (.int k) := by
        simp [DlfSummary.evalValWith, envIK, iterListEnv, List.lookup]
      have ht38 : DlfSummary.evalValWith onCIK true envIK M₀ m_t38 = some (.int ((prefixSum K i + k : ℕ) : ℤ)) := by
        unfold m_t38
        have hm1 := evW_mulLo_32 (bas := .s) (y := 1) hiter1 (evW_const 1) (by omega)
        simpa [Nat.mul_one, Nat.add_comm] using evW_add_32 (bas := .s) hm1 hc422 (by omega)
      have ⟨ht39, ht40⟩ := evW_fastDiv3_cvtData ht38 hgLt
      have et41 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIK M₀ m_t41 =
          some (if (prefixSum K i + k) % 3 * 8 = 0 then 1 else 0) :=
        evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht40 (evW_const 0) (by omega) (by decide))
      have et85 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIK M₀ m_t85 =
          some (if (prefixSum K i + k) % 3 * 8 = 8 then 1 else 0) :=
        evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht40 (evW_const 8) (by omega) (by decide))
      have et96 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIK M₀ m_t96 =
          some (if (prefixSum K i + k) % 3 * 8 = 16 then 1 else 0) :=
        evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht40 (evW_const 16) (by omega) (by decide))
      have et42 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIK M₀ m_t42 =
          some (parNat (((prefixSum K i + k) / 3 : ℕ) : ℤ) : ℤ) :=
        evalIntExt_of_evW (evW_and1_u32 ht39 (by omega))
      have ⟨ht108, ht109⟩ := evW_t107_t108_t109 (rv := rv) (cid := cid) (t := t) F hSafe hcid hiN hkK
      have et108 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIK M₀ m_t108 =
          some ((prefixSum K i + k : ℕ) : ℤ) := evalIntExt_of_evW ht108
      have et109 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIK M₀ m_t109 =
          some ((prefixSum K i + k : ℕ) : ℤ) := evalIntExt_of_evW ht109
      have ec1IK : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIK M₀ (.const 1) = some 1 :=
        evalIntExt_of_evW rfl
      have hwmod5 : warpObjId (t / 32) 0 % 5 = 4 := oWarp_mod5 (t / 32)
      have hparG : ((parNat (((prefixSum K i + k) / 3 : ℕ) : ℤ) : ℤ) % 2).toNat =
          parNat (((prefixSum K i + k) / 3 : ℕ) : ℤ) := by unfold parNat; omega
      have hparG' : ((parNat (((prefixSum K i + k : ℕ) : ℤ) / 3) : ℤ) % 2).toNat =
          parNat (((prefixSum K i + k : ℕ) : ℤ) / 3) := by unfold parNat; omega
      have hparG'' : ((parNat (((prefixSum K i : ℤ) + (k : ℤ)) / 3) : ℤ) % 2).toNat =
          parNat (((prefixSum K i : ℤ) + (k : ℤ)) / 3) := by unfold parNat; omega
      have hdivG : (((prefixSum K i + k) / 3 : ℕ) : ℤ) = ((prefixSum K i + k : ℕ) : ℤ) / 3 :=
        Int.natCast_ediv (prefixSum K i + k) 3
      have htoNatG : ((prefixSum K i : ℤ) + (k : ℤ)).toNat = prefixSum K i + k := by omega
      have hmodG : (prefixSum K i + k) % 3 = 0 ∨ (prefixSum K i + k) % 3 = 1 ∨ (prefixSum K i + k) % 3 = 2 := by omega
      rcases hmodG with hm | hm | hm <;>
        simp [evalItemsExtRV, show iterListEnv env [(1, k), (0, i)] = envIK from rfl,
          et41, et85, et96, et42, et108, et109, ec1IK, ifwb_1, ifwb_11, hwmod5, htoNatG,
          hm, hparG, hparG', hparG'', hdivG, rawActProj, mathInner, mkWarpSync, oWarp, oKVFull, oKVEmpty, oWg, oWarp_mod5]
    have ec1I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.const 1) = some 1 :=
      evalIntExt_of_evW rfl
    have hparI : ((parNat ((i / 3 : ℕ) : ℤ) : ℤ) % 2).toNat = parNat ((i / 3 : ℕ) : ℤ) := by unfold parNat; omega
    have hparI' : ((parNat ((i : ℤ) / 3) : ℤ) % 2).toNat = parNat ((i : ℤ) / 3) := by unfold parNat; omega
    have hdivI : ((i / 3 : ℕ) : ℤ) = (i : ℤ) / 3 := Int.natCast_ediv i 3
    have hmodI : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    have hsplitOuter :
        ([.op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
         .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
         .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2,
         .loop 1 569 3 m_t31 m_t35 th1 [
           .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
           .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
           .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
           .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
           .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
           .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
           .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 648 10 (.const 1) (.wgIssue wg) m_t108,
           .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
           .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
           .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
           .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
           .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
           .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
         ],
         .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
         .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
         .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2] : List SyncItemSummary) =
        ([.op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
          .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
          .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2] ++
         [.loop 1 569 3 m_t31 m_t35 th1 [
           .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
           .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
           .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
           .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
           .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
           .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
           .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 648 10 (.const 1) (.wgIssue wg) m_t108,
           .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
           .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
           .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
           .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
           .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
           .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
         ]]) ++
        [.op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
         .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
         .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2] := rfl
    have hpreQ :
        let r1 := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, i)]
          [.op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
           .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
           .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2]
        r1.1.flatMap rawActProj = [.waitParity (oQFull (i % 3)) (parNat ((i : ℤ) / 3))] ∧
        r1.2 = [] ∧
        (∀ x ∈ r1.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
      rcases hmodI with hm | hm | hm <;>
        simp [evalItemsExtRV, show iterListEnv env [(0, i)] = envI from rfl,
          et9, et17, et20, et10, hm, hparI, hparI', hdivI, rawActProj, oQFull]
    have hpostQ :
        let r3 := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, i)]
          [.op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
           .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
           .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2]
        r3.1.flatMap rawActProj = [.contrib (oQEmpty (i % 3)) 1] ∧
        r3.2 = [] ∧
        (∀ x ∈ r3.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
      rcases hmodI with hm | hm | hm <;>
        simp [evalItemsExtRV, show iterListEnv env [(0, i)] = envI from rfl,
          et9, et17, et20, ec1I, hm, rawActProj, oQEmpty]
    have hmidL :
        let r2 := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ [(0, i)]
          [.loop 1 569 3 m_t31 m_t35 th1 [
            .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
            .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
            .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
            .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
            .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
            .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
            .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
            .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
            .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
            .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
            .op 648 10 (.const 1) (.wgIssue wg) m_t108,
            .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
            .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
            .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
            .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
            .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
            .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
            .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
            .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
            .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
            .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
            .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
            .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
            .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
            .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
            .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
          ]]
        r2.1.flatMap rawActProj = ((List.range (K i)).flatMap (mathInner K wg (t / 32) i)).map (·.1) ∧
        r2.2 = [] ∧
        (∀ x ∈ r2.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
      by_cases hKi0 : K i = 0
      · dsimp only
        rw [evalItemsExtRV.eq_3]
        simp [evalItemsExtRV.eq_1, show iterListEnv env [(0, i)] = envI from rfl, et31, hKi0]
      · have et35' := et35 hKi0
        dsimp only
        rw [evalItemsExtRV.eq_3]
        simp only [evalItemsExtRV.eq_1, show iterListEnv env [(0, i)] = envI from rfl, et31, et35',
          hKi0, ne_eq, not_false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
          Option.getD_some, Int.toNat_natCast, List.nil_append, List.append_nil,
          foldl_pair_append_eq_flatMap, flatMap_flatMap_eq, List.map_flatMap]
        refine ⟨List.flatMap_congr fun k hk => (hinner k hk).1,
                List.flatMap_eq_nil_iff.mpr fun k hk => (hinner k hk).2.1, ?_⟩
        intro x hx hsym
        rw [List.mem_flatMap] at hx
        obtain ⟨k, hk, hxk⟩ := hx
        exact (hinner k hk).2.2 x hxk hsym
    dsimp only
    rw [hsplitOuter, evalItemsExtRV_append, evalItemsExtRV_append]
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.flatMap_append, hpreQ.1, hmidL.1, hpostQ.1, mathOuter, hdivI,
        List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
    · simp only [hpreQ.2.1, hmidL.2.1, hpostQ.2.1, List.nil_append]
    · intro x hx hsym
      rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx1 | hx2) | hx3
      · exact hpreQ.2.2 x hx1 hsym
      · exact hmidL.2.2 x hx2 hsym
      · exact hpostQ.2.2 x hx3 hsym
  have hsplitM :
      mathItemsT wg th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2 =
      [.op 32 0 (.const 1) (.warpCollective 10 4294967295) (.const 0),
       .op 71 1 (.const 1) (.barSyncAt 0 640) (.const 0),
       .op 404 2 (.const 1) (.warpCollective 0 4294967295) (.const 0)] ++
      [.loop 0 422 3 m_t1 m_t4 th0 [
         .op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
         .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
         .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2,
         .loop 1 569 3 m_t31 m_t35 th1 [
           .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
           .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
           .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
           .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
           .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
           .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
           .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 648 10 (.const 1) (.wgIssue wg) m_t108,
           .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
           .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
           .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
           .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
           .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
           .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
           .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
           .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
         ],
         .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
         .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
         .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2]] := rfl
  have hloopM :
      let rL := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ []
        [.loop 0 422 3 m_t1 m_t4 th0 [
           .op 460 0 m_t9 (.mbarWaitParity 152064 m_t10) nQ0,
           .op 460 1 m_t17 (.mbarWaitParity 152072 m_t10) nQ1,
           .op 460 2 m_t20 (.mbarWaitParity 152080 m_t10) nQ2,
           .loop 1 569 3 m_t31 m_t35 th1 [
             .op 585 0 m_t41 (.mbarWaitParity 152112 m_t42) nKV0,
             .op 585 1 m_t85 (.mbarWaitParity 152120 m_t42) nKV1,
             .op 585 2 m_t96 (.mbarWaitParity 152128 m_t42) nKV2,
             .op 612 3 (.const 1) (.warpCollective 11 4294967295) (.const 0),
             .op 612 4 (.const 1) (.wgCommit wg) (.const 0),
             .op 624 5 (.const 1) (.warpCollective 11 4294967295) (.const 0),
             .op 624 6 (.const 1) (.wgCommit wg) (.const 0),
             .op 636 7 (.const 1) (.warpCollective 11 4294967295) (.const 0),
             .op 636 8 (.const 1) (.wgCommit wg) (.const 0),
             .op 648 9 (.const 1) (.warpCollective 11 4294967295) (.const 0),
             .op 648 10 (.const 1) (.wgIssue wg) m_t108,
             .op 649 11 (.const 1) (.warpCollective 11 4294967295) (.const 0),
             .op 649 12 (.const 1) (.wgCommit wg) (.const 0),
             .op 650 13 (.const 1) (.wgWait wg 0) m_t109,
             .op 650 14 (.const 1) (.warpCollective 11 4294967295) (.const 0),
             .op 652 15 m_t41 (.mbarArrive 152136 (.const 1) (.const 0)) nKVE0,
             .op 652 16 m_t85 (.mbarArrive 152144 (.const 1) (.const 0)) nKVE1,
             .op 652 17 m_t96 (.mbarArrive 152152 (.const 1) (.const 0)) nKVE2,
             .op 731 18 (.const 1) (.warpCollective 1 4294967295) (.const 0),
             .op 735 19 (.const 1) (.warpCollective 1 4294967295) (.const 0),
             .op 739 20 (.const 1) (.warpCollective 1 4294967295) (.const 0),
             .op 743 21 (.const 1) (.warpCollective 1 4294967295) (.const 0),
             .op 847 22 (.const 1) (.warpCollective 1 4294967295) (.const 0),
             .op 851 23 (.const 1) (.warpCollective 1 4294967295) (.const 0),
             .op 856 24 (.const 1) (.warpCollective 1 4294967295) (.const 0),
             .op 860 25 (.const 1) (.warpCollective 1 4294967295) (.const 0)
           ],
           .op 883 4 m_t9 (.mbarArrive 152088 (.const 1) (.const 0)) nQE0,
           .op 883 5 m_t17 (.mbarArrive 152096 (.const 1) (.const 0)) nQE1,
           .op 883 6 m_t20 (.mbarArrive 152104 (.const 1) (.const 0)) nQE2]]
      rL.1.flatMap rawActProj = ((List.range N).flatMap (mathOuter K wg (t / 32))).map (·.1) ∧
      rL.2 = [] ∧
      (∀ x ∈ rL.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
    by_cases hN0 : 0 < N
    · have et4' := et4 hN0
      have hN0' : 0 < mqaN sz.Sq cid.x := hN0
      dsimp only
      rw [evalItemsExtRV.eq_3]
      simp only [evalItemsExtRV.eq_1, iterListEnv_nil, et1, et4', hN0, hN0', ↓reduceIte,
        bne_self_eq_false, Bool.false_eq_true, Option.getD_some, Int.toNat_natCast,
        List.nil_append, List.append_nil, foldl_pair_append_eq_flatMap, flatMap_flatMap_eq, List.map_flatMap]
      refine ⟨List.flatMap_congr fun i hi => (houter i hi).1,
              List.flatMap_eq_nil_iff.mpr fun i hi => (houter i hi).2.1, ?_⟩
      intro x hx hsym
      rw [List.mem_flatMap] at hx
      obtain ⟨i, hi, hxi⟩ := hx
      exact (houter i hi).2.2 x hxi hsym
    · have hNeq0 : N = 0 := by omega
      have hN0' : ¬0 < mqaN sz.Sq cid.x := hN0
      dsimp only
      rw [evalItemsExtRV.eq_3]
      simp [evalItemsExtRV.eq_1, iterListEnv_nil, et1, hN0, hN0', hNeq0]
  rw [hsplitM, evalItemsExtRV_append]
  have hpreM :
      let rP := evalItemsExtRV summary.carriedFolds summary.hasIntReduce t env M₀ []
        [.op 32 0 (.const 1) (.warpCollective 10 4294967295) (.const 0),
         .op 71 1 (.const 1) (.barSyncAt 0 640) (.const 0),
         .op 404 2 (.const 1) (.warpCollective 0 4294967295) (.const 0)]
      rP.1.flatMap rawActProj = (mkWarpSync (t / 32) 0 20 ++ mkBar0 ++ mkWarpSync (t / 32) 1 60).map (·.1) ∧
      rP.2 = [] ∧
      (∀ x ∈ rP.1, x.2.2 = true → ∃ o a, x.1 = .contrib o a ∧ o % 5 = 4) := by
    have hwmod5 : warpObjId (t / 32) 0 % 5 = 4 := oWarp_mod5 (t / 32)
    simp [evalItemsExtRV, iterListEnv_nil, ec1_0, ifwb_0, ifwb_10, hwmod5, rawActProj,
      mkWarpSync, mkBar0, oWarp, oBar0, oWarp_mod5]
  refine ⟨?_, ?_, fun _ => ?_⟩
  · simp only [List.flatMap_append, hpreM.1, hloopM.1, mathProg, List.map_append, List.append_assoc]
  · simp only [hpreM.2.1, hloopM.2.1, List.nil_append, List.map_nil]
  · apply numberRawActs_cnts_mod5_4
    intro x hx hsym
    rw [List.mem_append] at hx
    rcases hx with hxP | hxL
    · exact hpreM.2.2 x hxP hsym
    · exact hloopM.2.2 x hxL hsym

private theorem evalTma4xIterRV_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (i : Nat) (hiN : i < mqaN sz.Sq cid.x)
    (u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
     u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2 : SymTerm) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let hK : ∀ j < N, K j < 4294967296 := fun j _ => by
      have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
    let slots := mkMqaSlots N K hK
    let env := rvThreadEnv rv L cid 512
    ∀ q ∈ List.range (K i / 4),
      let rQ := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ [(1, q), (0, i)]
        (tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
         tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
         tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
         tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
      rQ.1.flatMap rawActProj =
        ((tmaInner K slots i (4 * q) ++ tmaInner K slots i (4 * q + 1) ++
          tmaInner K slots i (4 * q + 2) ++ tmaInner K slots i (4 * q + 3)).map (·.1)) ∧
      rQ.2.map (fun cp => cp.map (·.1)) =
        ((kvCopies K slots i (4 * q) ++ kvCopies K slots i (4 * q + 1) ++
          kvCopies K slots i (4 * q + 2) ++ kvCopies K slots i (4 * q + 3)).map (fun cp => cp.map (·.1))) := by
  dsimp only
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt : ∀ j < N, K j < 4294967296 := fun j _ => by
    have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
  have hK_lt31 : ∀ j, K j < 2 ^ 31 := fun j => by
    have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
  set slots := mkMqaSlots N K hK_lt
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  obtain ⟨m192, hm192, hb192⟩ := F.htmap192
  obtain ⟨m320, hm320, hb320⟩ := F.htmap320
  set env := rvThreadEnv rv L cid 512
  have eb192 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 192)) = some 32768 :=
    fun iters => evalIntExt_tmapBytes hm192 hb192
  have eb320 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 320)) = some 1024 :=
    fun iters => evalIntExt_tmapBytes hm320 hb320
  intro q hqR
  have hqLt : q < K i / 4 := List.mem_range.mp hqR
  set envIQ := iterListEnv env [(1, q), (0, i)]
  set onCIQ := DlfSummary.evalCarried summary.carriedFolds envIQ M₀
  have htidQ : DlfSummary.evalValWith onCIQ true envIQ M₀ (.var .tid) = some (.int 512) := by
    simp [DlfSummary.evalValWith, envIQ, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
  have hi0Q : DlfSummary.evalValWith onCIQ true envIQ M₀ (.var (.iter 0)) = some (.int i) := by
    simp [DlfSummary.evalValWith, envIQ, iterListEnv, List.lookup]
  have hi1Q : DlfSummary.evalValWith onCIQ true envIQ M₀ (.var (.iter 1)) = some (.int q) := by
    simp [DlfSummary.evalValWith, envIQ, iterListEnv, List.lookup]
  have hc118Q : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t146 = some (.int (prefixSum K i : ℤ)) := by
    unfold m_t146
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
      show envIQ (.iter 0) = some (.int i) by simp [envIQ, iterListEnv, List.lookup], Option.bind_some]
    exact (evalCarried_both F hSafe hcid [(1, q), (0, i)] i (Nat.le_of_lt hiN)).2
  have ht145 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t145 = some (.int ((4 * q : ℕ) : ℤ)) := by
    unfold m_t145; have := hK_lt31 i
    simpa [Nat.mul_comm] using evW_mulLo_32 (bas := .s) (y := 4) hi1Q (evW_const 4) (by omega)
  have eslotQ : ∀ b : ℕ, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envIQ M₀ (mkSlotInner b) =
      some ((b + 512 + 67108864 * q + 288230376151711744 * i : ℕ) : ℤ) := fun b => by
    apply evalIntExt_of_evW; unfold mkSlotInner m_t368 m_t369
    have h1 := evW_zadd (evW_const b) htidQ
    have h2 := evW_zmul (evW_const 67108864) hi1Q
    have h3 := evW_zmul (evW_const 288230376151711744) hi0Q
    simpa [Nat.cast_add, Nat.cast_mul] using evW_zadd (evW_zadd h1 h2) h3
  have hslotA_eq : ∀ d < 4,
      slots.kvA i (4 * q + d) =
        (if d = 0 then 212992 else if d = 1 then 241664 else if d = 2 then 269312 else 296960) +
          512 + 67108864 * q + 288230376151711744 * i := fun d hd => by
    dsimp only [slots, mkMqaSlots, mqaKvSlotA]
    have hlt : 4 * q + d < K i / 4 * 4 := by omega
    have hmod : (4 * q + d) % 4 = d := by omega
    have hdiv : (4 * q + d) / 4 = q := by omega
    simp [hlt, hmod, hdiv]
  have hslotB_eq : ∀ d < 4,
      slots.kvB i (4 * q + d) =
        (if d = 0 then 217088 else if d = 1 then 245760 else if d = 2 then 273408 else 301056) +
          512 + 67108864 * q + 288230376151711744 * i := fun d hd => by
    dsimp only [slots, mkMqaSlots, mqaKvSlotB]
    have hlt : 4 * q + d < K i / 4 * 4 := by omega
    have hmod : (4 * q + d) % 4 = d := by omega
    have hdiv : (4 * q + d) / 4 = q := by omega
    simp [hlt, hmod, hdiv]
  have hgLt : ∀ d < 4, prefixSum K i + (4 * q + d) < 4294967296 := fun d hd =>
    Nat.lt_trans (prefixSum_add_lt hiN (by omega)) hprefLt
  -- Step 0 (`4*q`)
  have ht147 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t147 = some (.int ((prefixSum K i + 4 * q : ℕ) : ℤ)) := by
    unfold m_t147; simpa [Nat.add_comm] using evW_add_32 (bas := .s) ht145 hc118Q (by have := hgLt 0 (by decide); omega)
  have ⟨ht148, ht149⟩ := evW_fastDiv3_cvtData ht147 (hgLt 0 (by decide))
  have hblk0 := eval_tmaKvBlockT (env := envIQ) (M₀ := M₀) (act := true)
    (sW := 198) (sA := 208) (sB := 212) (sArr := 214) (p0 := 0)
    (g0 := m_t150) (g1 := m_t286) (g2 := m_t327) (par := m_t151)
    (slA := mkSlotInner 212992) (slB := mkSlotInner 217088)
    (w0 := u0w0) (w1 := u0w1) (w2 := u0w2) (a0 := u0a0) (a1 := u0a1) (a2 := u0a2)
    (s := (prefixSum K i + 4 * q) % 3) (parV := parNat ((((prefixSum K i + 4 * q) / 3 : ℕ) : ℤ) - 1))
    (slAV := slots.kvA i (4 * q)) (slBV := slots.kvB i (4 * q))
    (Nat.mod_lt _ (by decide)) (by unfold parNat; omega)
    (by unfold m_t150 m_t149 m_t148 mkEq64
        simpa [show ((prefixSum K i + 4 * q) % 3) * 8 = 0 ↔ (prefixSum K i + 4 * q) % 3 = 0 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht149 (evW_const 0) (by omega) (by decide)))
    (by unfold m_t286 m_t149 m_t148 mkEq64
        simpa [show ((prefixSum K i + 4 * q) % 3) * 8 = 8 ↔ (prefixSum K i + 4 * q) % 3 = 1 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht149 (evW_const 8) (by omega) (by decide)))
    (by unfold m_t327 m_t149 m_t148 mkEq64
        simpa [show ((prefixSum K i + 4 * q) % 3) * 8 = 16 ↔ (prefixSum K i + 4 * q) % 3 = 2 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht149 (evW_const 16) (by omega) (by decide)))
    (fun _ => by unfold m_t151 m_t148 mkNotAnd1; exact evalIntExt_of_evW (evW_not_and1_u32 ht148 (by have := hgLt 0 (by decide); omega)))
    (fun _ => by rw [show slots.kvA i (4 * q) = slots.kvA i (4 * q + 0) from rfl, hslotA_eq 0 (by decide)]; simpa using eslotQ 212992)
    (fun _ => by rw [show slots.kvB i (4 * q) = slots.kvB i (4 * q + 0) from rfl, hslotB_eq 0 (by decide)]; simpa using eslotQ 217088)
    (eb192 [(1, q), (0, i)]) (eb320 [(1, q), (0, i)]) 512 [(1, q), (0, i)] rfl
  -- Step 1 (`4*q + 1`)
  have ht381 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t381 = some (.int ((prefixSum K i + (4 * q + 1) : ℕ) : ℤ)) := by
    unfold m_t381; have h1 := evW_add_32 (bas := .s) (y := 1) ht145 (evW_const 1) (by have := hK_lt31 i; omega)
    simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118Q (by have := hgLt 1 (by decide); omega)
  have ⟨ht382, ht383⟩ := evW_fastDiv3_cvtData ht381 (hgLt 1 (by decide))
  have hblk1 := eval_tmaKvBlockT (env := envIQ) (M₀ := M₀) (act := true)
    (sW := 227) (sA := 236) (sB := 240) (sArr := 241) (p0 := 12)
    (g0 := m_t384) (g1 := m_t388) (g2 := m_t391) (par := m_t385)
    (slA := mkSlotInner 241664) (slB := mkSlotInner 245760)
    (w0 := u1w0) (w1 := u1w1) (w2 := u1w2) (a0 := u1a0) (a1 := u1a1) (a2 := u1a2)
    (s := (prefixSum K i + (4 * q + 1)) % 3) (parV := parNat ((((prefixSum K i + (4 * q + 1)) / 3 : ℕ) : ℤ) - 1))
    (slAV := slots.kvA i (4 * q + 1)) (slBV := slots.kvB i (4 * q + 1))
    (Nat.mod_lt _ (by decide)) (by unfold parNat; omega)
    (by unfold m_t384 m_t383 m_t382 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 1)) % 3) * 8 = 0 ↔ (prefixSum K i + (4 * q + 1)) % 3 = 0 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht383 (evW_const 0) (by omega) (by decide)))
    (by unfold m_t388 m_t383 m_t382 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 1)) % 3) * 8 = 8 ↔ (prefixSum K i + (4 * q + 1)) % 3 = 1 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht383 (evW_const 8) (by omega) (by decide)))
    (by unfold m_t391 m_t383 m_t382 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 1)) % 3) * 8 = 16 ↔ (prefixSum K i + (4 * q + 1)) % 3 = 2 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht383 (evW_const 16) (by omega) (by decide)))
    (fun _ => by unfold m_t385 m_t382 mkNotAnd1; exact evalIntExt_of_evW (evW_not_and1_u32 ht382 (by have := hgLt 1 (by decide); omega)))
    (fun _ => by rw [hslotA_eq 1 (by decide)]; simpa using eslotQ 241664)
    (fun _ => by rw [hslotB_eq 1 (by decide)]; simpa using eslotQ 245760)
    (eb192 [(1, q), (0, i)]) (eb320 [(1, q), (0, i)]) 512 [(1, q), (0, i)] rfl
  -- Step 2 (`4*q + 2`)
  have ht399 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t399 = some (.int ((prefixSum K i + (4 * q + 2) : ℕ) : ℤ)) := by
    unfold m_t399; have h1 := evW_add_32 (bas := .s) (y := 2) ht145 (evW_const 2) (by have := hK_lt31 i; omega)
    simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118Q (by have := hgLt 2 (by decide); omega)
  have ⟨ht400, ht401⟩ := evW_fastDiv3_cvtData ht399 (hgLt 2 (by decide))
  have hblk2 := eval_tmaKvBlockT (env := envIQ) (M₀ := M₀) (act := true)
    (sW := 254) (sA := 263) (sB := 267) (sArr := 268) (p0 := 24)
    (g0 := m_t402) (g1 := m_t406) (g2 := m_t409) (par := m_t403)
    (slA := mkSlotInner 269312) (slB := mkSlotInner 273408)
    (w0 := u2w0) (w1 := u2w1) (w2 := u2w2) (a0 := u2a0) (a1 := u2a1) (a2 := u2a2)
    (s := (prefixSum K i + (4 * q + 2)) % 3) (parV := parNat ((((prefixSum K i + (4 * q + 2)) / 3 : ℕ) : ℤ) - 1))
    (slAV := slots.kvA i (4 * q + 2)) (slBV := slots.kvB i (4 * q + 2))
    (Nat.mod_lt _ (by decide)) (by unfold parNat; omega)
    (by unfold m_t402 m_t401 m_t400 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 2)) % 3) * 8 = 0 ↔ (prefixSum K i + (4 * q + 2)) % 3 = 0 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht401 (evW_const 0) (by omega) (by decide)))
    (by unfold m_t406 m_t401 m_t400 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 2)) % 3) * 8 = 8 ↔ (prefixSum K i + (4 * q + 2)) % 3 = 1 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht401 (evW_const 8) (by omega) (by decide)))
    (by unfold m_t409 m_t401 m_t400 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 2)) % 3) * 8 = 16 ↔ (prefixSum K i + (4 * q + 2)) % 3 = 2 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht401 (evW_const 16) (by omega) (by decide)))
    (fun _ => by unfold m_t403 m_t400 mkNotAnd1; exact evalIntExt_of_evW (evW_not_and1_u32 ht400 (by have := hgLt 2 (by decide); omega)))
    (fun _ => by rw [hslotA_eq 2 (by decide)]; simpa using eslotQ 269312)
    (fun _ => by rw [hslotB_eq 2 (by decide)]; simpa using eslotQ 273408)
    (eb192 [(1, q), (0, i)]) (eb320 [(1, q), (0, i)]) 512 [(1, q), (0, i)] rfl
  -- Step 3 (`4*q + 3`)
  have ht417 : DlfSummary.evalValWith onCIQ true envIQ M₀ m_t417 = some (.int ((prefixSum K i + (4 * q + 3) : ℕ) : ℤ)) := by
    unfold m_t417; have h1 := evW_add_32 (bas := .s) (y := 3) ht145 (evW_const 3) (by have := hK_lt31 i; omega)
    simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118Q (by have := hgLt 3 (by decide); omega)
  have ⟨ht418, ht419⟩ := evW_fastDiv3_cvtData ht417 (hgLt 3 (by decide))
  have hblk3 := eval_tmaKvBlockT (env := envIQ) (M₀ := M₀) (act := true)
    (sW := 281) (sA := 290) (sB := 294) (sArr := 295) (p0 := 36)
    (g0 := m_t420) (g1 := m_t422) (g2 := m_t423) (par := m_t421)
    (slA := mkSlotInner 296960) (slB := mkSlotInner 301056)
    (w0 := u3w0) (w1 := u3w1) (w2 := u3w2) (a0 := u3a0) (a1 := u3a1) (a2 := u3a2)
    (s := (prefixSum K i + (4 * q + 3)) % 3) (parV := parNat ((((prefixSum K i + (4 * q + 3)) / 3 : ℕ) : ℤ) - 1))
    (slAV := slots.kvA i (4 * q + 3)) (slBV := slots.kvB i (4 * q + 3))
    (Nat.mod_lt _ (by decide)) (by unfold parNat; omega)
    (by unfold m_t420 m_t419 m_t418 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 3)) % 3) * 8 = 0 ↔ (prefixSum K i + (4 * q + 3)) % 3 = 0 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 0) ht419 (evW_const 0) (by omega) (by decide)))
    (by unfold m_t422 m_t419 m_t418 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 3)) % 3) * 8 = 8 ↔ (prefixSum K i + (4 * q + 3)) % 3 = 1 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 8) ht419 (evW_const 8) (by omega) (by decide)))
    (by unfold m_t423 m_t419 m_t418 mkEq64
        simpa [show ((prefixSum K i + (4 * q + 3)) % 3) * 8 = 16 ↔ (prefixSum K i + (4 * q + 3)) % 3 = 2 by omega] using
          evalIntExt_of_evW (evW_setp_eq_s64 (y := 16) ht419 (evW_const 16) (by omega) (by decide)))
    (fun _ => by unfold m_t421 m_t418 mkNotAnd1; exact evalIntExt_of_evW (evW_not_and1_u32 ht418 (by have := hgLt 3 (by decide); omega)))
    (fun _ => by rw [hslotA_eq 3 (by decide)]; simpa using eslotQ 296960)
    (fun _ => by rw [hslotB_eq 3 (by decide)]; simpa using eslotQ 301056)
    (eb192 [(1, q), (0, i)]) (eb320 [(1, q), (0, i)]) 512 [(1, q), (0, i)] rfl
  simp only [evalItemsExtRV_append, List.flatMap_append, List.map_append,
    hblk0.1, hblk0.2, hblk1.1, hblk1.2, hblk2.1, hblk2.2, hblk3.1, hblk3.2,
    ↓reduceIte, tmaInner, kvCopies, List.map_cons, List.map_nil]
  exact ⟨rfl, rfl⟩

private theorem evalTmaOuterRV_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
     u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
     u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
     r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
     r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 : SymTerm) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let hK : ∀ j < N, K j < 4294967296 := fun j _ => by
      have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
    let slots := mkMqaSlots N K hK
    let env := rvThreadEnv rv L cid 512
    ∀ i ∈ List.range N,
      let rO := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ [(0, i)]
        ([.op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
          .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
          .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
          .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
          .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
          .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
          .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
          .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
          .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
          .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
          .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
          .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
          .loop 1 185 12 m_t139 m_t143 th1 (
            tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
            tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
            tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
            tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
        ] ++
          tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
          tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
          tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)
      rO.1.flatMap rawActProj = (tmaOuter N K slots i).map (·.1) ∧
      rO.2.map (fun cp => cp.map (·.1)) = (outerCopies N K slots i).map (fun cp => cp.map (·.1)) := by
  dsimp only
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt : ∀ j < N, K j < 4294967296 := fun j _ => by
    have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
  have hK_lt31 : ∀ j, K j < 2 ^ 31 := fun j => by
    have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
  set slots := mkMqaSlots N K hK_lt
  have hprefLt : prefixSum K N < 4294967296 := mqa_prefixSum_lt F.hValid F.hTotal cid.x
  have hSqLt : sz.Sq < 2 ^ 25 := by have := hSafe.2.1; omega
  have hNLt : N < 2 ^ 25 := by unfold N mqaN; split_ifs <;> omega
  obtain ⟨m64, hm64, hb64⟩ := F.htmap64
  obtain ⟨m192, hm192, hb192⟩ := F.htmap192
  obtain ⟨m320, hm320, hb320⟩ := F.htmap320
  obtain ⟨m448, hm448, hb448⟩ := F.htmap448
  set env := rvThreadEnv rv L cid 512
  have ec1 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce (iterListEnv env iters) M₀ (.const 1) = some 1 :=
    fun _ => evalIntExt_of_evW rfl
  have eb64 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 64)) = some 16384 :=
    fun iters => evalIntExt_tmapBytes hm64 hb64
  have eb192 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 192)) = some 32768 :=
    fun iters => evalIntExt_tmapBytes hm192 hb192
  have eb320 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 320)) = some 1024 :=
    fun iters => evalIntExt_tmapBytes hm320 hb320
  have eb448 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 448)) = some 512 :=
    fun iters => evalIntExt_tmapBytes hm448 hb448
  intro i hiR
  have hiN : i < N := List.mem_range.mp hiR
  set envI := iterListEnv env [(0, i)]
  set onCI := DlfSummary.evalCarried summary.carriedFolds envI M₀
  have hEBI := envBase_rv (rv := rv) (cid := cid) (t := 512) F [(0, i)]
  have hiterI : DlfSummary.evalValWith onCI true envI M₀ (.var (.iter 0)) = some (.int i) := by
    simp [DlfSummary.evalValWith, envI, iterListEnv]
  have htidI : DlfSummary.evalValWith onCI true envI M₀ (.var .tid) = some (.int 512) := by
    simp [DlfSummary.evalValWith, envI, iterListEnv, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
  -- Q wait & prefetch guards
  have ht6 : DlfSummary.evalValWith onCI true envI M₀ m_t6 = some (.int i) := by
    simpa [m_t6, Nat.mul_one] using evW_mulLo_32 (bas := .s) (y := 1) hiterI (evW_const 1) (by omega)
  have ht114 : DlfSummary.evalValWith onCI true envI M₀ m_t114 = some (.int ((i + 1 : ℕ) : ℤ)) :=
    evW_add_32 (bas := .s) (y := 1) ht6 (evW_const 1) (by omega)
  have ⟨ht115, ht116⟩ := evW_fastDiv3_cvt ht114 (by omega)
  have ht117 : DlfSummary.evalValWith onCI true envI M₀ m_t117 = some (.int (if (i + 1) % 3 * 8 = 0 then 1 else 0)) := by
    unfold m_t117 m_t116 m_t115 mkEq64; exact evW_setp_eq_s64 (y := 0) ht116 (evW_const 0) (by omega) (by decide)
  have ht119 : DlfSummary.evalValWith onCI true envI M₀ m_t119 = some (.int (if (i + 1) % 3 * 8 = 8 then 1 else 0)) := by
    unfold m_t119 m_t116 m_t115 mkEq64; exact evW_setp_eq_s64 (y := 8) ht116 (evW_const 8) (by omega) (by decide)
  have ht120 : DlfSummary.evalValWith onCI true envI M₀ m_t120 = some (.int (if (i + 1) % 3 * 8 = 16 then 1 else 0)) := by
    unfold m_t120 m_t116 m_t115 mkEq64; exact evW_setp_eq_s64 (y := 16) ht116 (evW_const 16) (by omega) (by decide)
  have et117 := evalIntExt_of_evW ht117
  have et119 := evalIntExt_of_evW ht119
  have et120 := evalIntExt_of_evW ht120
  have et118 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t118 =
      some (parNat ((((i + 1) / 3 : ℕ) : ℤ) - 1) : ℤ) := by
    unfold m_t118 m_t115 mkNotAnd1; exact evalIntExt_of_evW (evW_not_and1_u32 ht115 (by omega))
  have ht121 : DlfSummary.evalValWith onCI true envI M₀ m_t121 = some (.int (if i + 1 < N then 1 else 0)) := by
    unfold m_t121 mkCtaQIdx
    have hN132 : N * 132 < 2 ^ 25 := by unfold N mqaN; split_ifs <;> omega
    have hqIdx := evW_add_32 (bas := .s) (evW_var hEBI.hcx) (evW_mulLo_32 (bas := .s) (y := 132) hiterI (evW_const 132) (by omega)) (by omega)
    have hadd := evW_add_32 (bas := .s) (y := 132) hqIdx (evW_const 132) (by omega)
    have ht0I := (evW_t0_t1_t4 (onC := onCI) (allowR := true) (M₀ := M₀) hEBI hSafe hcid).1
    have hge := evW_setp_ge_u32 hadd ht0I (by omega) (by omega)
    have hnot := evW_pnot hge
    rw [hnot]; exact congrArg (fun z => some (Val.int z)) (by
      have hiff : ¬((sz.Sq + 1) / 2 ≤ cid.x + i * 132 + 132) ↔ i + 1 < N := by
        unfold N mqaN at hiN ⊢; split_ifs at hiN ⊢ <;> omega
      simp [hiff])
  have et122 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t122 =
      some (if (i + 1 < N) ∧ ((i + 1) % 3 * 8 = 0) then 1 else 0) := by
    unfold m_t122; exact evalIntExt_of_evW (evW_pand ht121 ht117)
  have et131 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t131 =
      some (if (i + 1 < N) ∧ ((i + 1) % 3 * 8 = 8) then 1 else 0) := by
    unfold m_t131; exact evalIntExt_of_evW (evW_pand ht121 ht119)
  have et134 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ m_t134 =
      some (if (i + 1 < N) ∧ ((i + 1) % 3 * 8 = 16) then 1 else 0) := by
    unfold m_t134; exact evalIntExt_of_evW (evW_pand ht121 ht120)
  have eslotOuter : ∀ b : ℕ, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (mkSlotOuter b) =
      some ((b + 512 + 67108864 * i : ℕ) : ℤ) := fun b => by
    apply evalIntExt_of_evW
    unfold mkSlotOuter m_t123
    have h1 := evW_zadd (evW_const b) htidI
    have h2 := evW_zmul (evW_const 67108864) hiterI
    simpa [Nat.cast_add, Nat.cast_mul] using evW_zadd h1 h2
  -- Inner KV 4x loop guard & trips
  have ht30 : DlfSummary.evalValWith onCI true envI M₀ m_t30 = some (.int (K i : ℤ)) :=
    evW_mkKvTrips (onC := onCI) (allowR := true) F hEBI hSafe hcid hiN
      (show envI (.iter 0) = some (.int i) by simp [envI, iterListEnv])
  have ht31 : DlfSummary.evalValWith onCI true envI M₀ m_t31 = some (.int (if K i ≠ 0 then 1 else 0)) :=
    evW_pnot (evW_setp_eq_s32 (y := 0) ht30 (evW_const 0) (hK_lt31 i) (by decide))
  have ht138 : DlfSummary.evalValWith onCI true envI M₀ m_t138 =
      some (.int (if 0 < K i ∧ K i < 4 then 1 else 0)) := by
    unfold m_t138
    have hadd := evW_add_32_mod (bas := .s) ht30 (evW_const 4294967295)
    by_cases h0 : K i = 0
    · have hmod : ((K i : ℤ) + 4294967295) % 2 ^ 32 = (4294967295 : ℕ) := by omega
      rw [hmod] at hadd
      have hlt := evW_setp_lt_u32 (y := 3) hadd (evW_const 3) (by decide) (by decide)
      rw [hlt]; exact congrArg (fun z => some (Val.int z)) (by simp [h0])
    · have hmod : ((K i : ℤ) + 4294967295) % 2 ^ 32 = ((K i - 1 : ℕ) : ℤ) := by have := hK_lt31 i; omega
      rw [hmod] at hadd
      have hlt := evW_setp_lt_u32 (y := 3) hadd (evW_const 3) (by have := hK_lt31 i; omega) (by decide)
      rw [hlt]; exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : K i < 4 <;> simp [h0, h4] <;> omega)
  have ht139 : DlfSummary.evalValWith onCI true envI M₀ m_t139 =
      some (.int (if 4 ≤ K i then 1 else 0)) := by
    unfold m_t139
    have h := evW_pand ht31 (evW_pnot ht138)
    rw [h]; exact congrArg (fun z => some (Val.int z)) (by by_cases h4 : 4 ≤ K i <;> simp [h4] <;> omega)
  have et139 := evalIntExt_of_evW ht139
  have ht140 : DlfSummary.evalValWith onCI true envI M₀ m_t140 = some (.int ((K i % 4 : ℕ) : ℤ)) := by
    unfold m_t140
    have h := evW_and_b32 (y := 3) ht30 (evW_const 3) (by have := hK_lt31 i; omega) (by decide)
    rw [nat_and_3] at h; exact h
  have ht143 : DlfSummary.evalValWith onCI true envI M₀ m_t143 =
      some (.int ((if 4 ≤ K i then K i / 4 else 1 : ℕ) : ℤ)) := by
    unfold m_t143 m_t142
    have hsub := evW_sub_32 (bas := .s) ht30 ht140 (Nat.mod_le _ _) (by have := hK_lt31 i; omega)
    have hadd := evW_add_32_mod (bas := .s) hsub (evW_const 4294967292)
    have hcvt : DlfSummary.evalValWith onCI true envI M₀ m_t141 =
        some (.int (toSigned .w32 (((K i - K i % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) % 2 ^ 64)) := by
      unfold m_t141
      exact evW_cvt_s32_u64 hadd (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    have hKeq : K i - K i % 4 = K i / 4 * 4 := by omega
    by_cases h4 : 4 ≤ K i
    · have h1 : (((K i - K i % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) = ((K i / 4 * 4 - 4 : ℕ) : ℤ) := by
        have hlt : K i < 2 ^ 31 := hK_lt31 i
        have hmod : (((K i - K i % 4 : ℕ) + 4294967292 : ℤ)) = 2 ^ 32 + ((K i / 4 * 4 - 4 : ℕ) : ℤ) := by omega
        rw [hmod, Int.add_emod_left, Int.emod_eq_of_lt (by omega) (by omega)]
      have hv : toSigned .w32 (((K i - K i % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) % 2 ^ 64 =
          ((K i / 4 * 4 - 4 : ℕ) : ℤ) := by
        have hlt : K i < 2 ^ 31 := hK_lt31 i
        rw [h1]
        have hs : toSigned .w32 ((K i / 4 * 4 - 4 : ℕ) : ℤ) = ((K i / 4 * 4 - 4 : ℕ) : ℤ) := by
          unfold toSigned; rw [if_neg]; simp only [Width.bits]; omega
        rw [hs, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hv] at hcvt
      have hdiv := evW_div_s64 hcvt (evW_const 4) (by omega) (by have := hK_lt31 i; omega) (by decide)
      have hd : (((K i / 4 * 4 - 4 : ℕ) : ℤ).tdiv 4) % 2 ^ 64 = ((K i / 4 - 1 : ℕ) : ℤ) := by
        have hlt : K i < 2 ^ 31 := hK_lt31 i
        rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [hd] at hdiv
      have hmax := evW_max_s64_signed (evW_const 0) hdiv (by decide) (by decide) (by omega) (by have := hK_lt31 i; omega)
      have hm : max (0 : ℤ) ((K i / 4 - 1 : ℕ) : ℤ) % 2 ^ 64 = ((K i / 4 - 1 : ℕ) : ℤ) := by
        have hlt : K i < 2 ^ 31 := hK_lt31 i
        rw [max_eq_right (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hm] at hmax
      have hadd1 := evW_add_64 (bas := .s) (y := 1) hmax (evW_const 1) (by have := hK_lt31 i; omega)
      simp only [h4, ↓reduceIte]; rw [hadd1]; exact congrArg (fun z => some (Val.int z)) (by omega)
    · have hdiv0 : K i - K i % 4 = 0 := by omega
      have hv : toSigned .w32 (((K i - K i % 4 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) % 2 ^ 64 = (2 ^ 64 - 4 : ℤ) := by
        rw [hdiv0]
        have h1 : (((0 : ℕ) + 4294967292 : ℤ) % 2 ^ 32) = 4294967292 := by
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
        rw [h1]
        have hs : toSigned .w32 4294967292 = -4 := by
          unfold toSigned; rw [if_pos]; · simp only [Width.bits]; omega
          · simp only [Width.bits]; omega
        rw [hs]
        have h3 : (-4 : ℤ) = (-1) * (2 ^ 64) + (2 ^ 64 - 4) := by omega
        rw [h3, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hv] at hcvt
      have hdiv : DlfSummary.evalValWith onCI true envI M₀
          (.app2 (.ibin .div ⟨.s, .w64⟩) m_t141 (.const 4)) = some (.int ((2 ^ 64 - 1 : ℤ))) := by
        have h1 : toSigned .w64 (2 ^ 64 - 4) = -4 := by
          unfold toSigned; rw [if_pos]; · simp only [Width.bits]; omega
          · simp only [Width.bits]; omega
        have h2 : toSigned .w64 4 = 4 := by
          unfold toSigned; rw [if_neg]; simp only [Width.bits]; omega
        have h3 : (-4 : ℤ).tdiv 4 = -1 := by decide
        have h4m : (-1 : ℤ) % 2 ^ 64 = 2 ^ 64 - 1 := by
          rw [show (-1 : ℤ) = (-1) * (2 ^ 64) + (2 ^ 64 - 1) by omega,
              Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [DlfSummary.evalValWith, hcvt, evW_const 4]
        · simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
            Fn2.eval, IBin.eval, ITy.read, Width.bits, h1, h2, h3,
            show (4 : ℤ) ≠ 0 by decide, show ¬((-4 : ℤ) = -2 ^ (64 - 1) ∧ (4 : ℤ) = -1) by omega,
            and_false, or_false, Option.map_some, Option.some.injEq, Val.int.injEq]
          exact h4m
        · intro _ _ _ h; cases h
      have hmax : DlfSummary.evalValWith onCI true envI M₀
          (.app2 (.ibin .max ⟨.s, .w64⟩) (.const 0) (.app2 (.ibin .div ⟨.s, .w64⟩) m_t141 (.const 4))) =
          some (.int ((0 : ℕ) : ℤ)) := by
        have h1 : toSigned .w64 0 = 0 := by
          unfold toSigned; rw [if_neg]; simp only [Width.bits]; omega
        have h2 : toSigned .w64 (2 ^ 64 - 1) = -1 := by
          unfold toSigned; rw [if_pos]; · simp only [Width.bits]; omega
          · simp only [Width.bits]; omega
        rw [DlfSummary.evalValWith, evW_const 0, hdiv]
        · simp only [Option.bind_eq_bind, Option.bind_some, Fn2.evalVal, Fn2.isData, Bool.false_eq_true, ↓reduceIte,
            Fn2.eval, IBin.eval, ITy.read, Width.bits, h1, h2,
            Option.map_some, Option.some.injEq, Val.int.injEq, Nat.cast_zero]
          rw [max_eq_left (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
        · intro _ _ _ h; cases h
      have hadd1 := evW_add_64 (bas := .s) (x := 0) (y := 1) hmax (evW_const 1) (by omega)
      simp only [h4, ↓reduceIte]; exact hadd1
  have et143 := evalIntExt_of_evW ht143
  -- 4x unrolled inner loop evaluation
  have h4x_iter := evalTma4xIterRV_match (rv := rv) F hSafe hcid i hiN
    u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
    u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
  -- 3 remainder blocks (`K i % 4 > 0, 1, 2`)
  have hc118I : DlfSummary.evalValWith onCI true envI M₀ m_t146 = some (.int (prefixSum K i : ℤ)) := by
    unfold m_t146
    simp only [DlfSummary.evalValWith, Option.bind_eq_bind,
      show envI (.iter 0) = some (.int i) by simp [envI, iterListEnv], Option.bind_some]
    exact (evalCarried_both F hSafe hcid [(0, i)] i (Nat.le_of_lt hiN)).2
  have ht429 : DlfSummary.evalValWith onCI true envI M₀ m_t429 = some (.int (if 0 < K i % 4 then 1 else 0)) := by
    unfold m_t429
    have h := evW_pand ht31 (evW_pnot (evW_setp_eq_s32 (y := 0) ht140 (evW_const 0) (by omega) (by decide)))
    rw [h]; exact congrArg (fun z => some (Val.int z)) (by by_cases h0 : 0 < K i % 4 <;> simp [h0] <;> omega)
  have ht459 : DlfSummary.evalValWith onCI true envI M₀ m_t459 = some (.int (if 1 < K i % 4 then 1 else 0)) := by
    unfold m_t459
    have h := evW_pand ht429 (evW_pnot (evW_setp_eq_s32 (y := 1) ht140 (evW_const 1) (by omega) (by decide)))
    rw [h]; exact congrArg (fun z => some (Val.int z)) (by by_cases h1 : 1 < K i % 4 <;> simp [h1] <;> omega)
  have ht478 : DlfSummary.evalValWith onCI true envI M₀ m_t478 = some (.int (if 2 < K i % 4 then 1 else 0)) := by
    unfold m_t478
    have h := evW_pand ht459 (evW_pnot (evW_setp_eq_s32 (y := 2) ht140 (evW_const 2) (by omega) (by decide)))
    rw [h]; exact congrArg (fun z => some (Val.int z)) (by by_cases h2 : 2 < K i % 4 <;> simp [h2] <;> omega)
  have ht430 : DlfSummary.evalValWith onCI true envI M₀ m_t430 =
      some (.int ((if K i = 0 then 4 else K i / 4 * 4 : ℕ) : ℤ)) := by
    unfold m_t430
    rw [DlfSummary.evalValWith, ht138]
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases hlt4 : 0 < K i ∧ K i < 4
    · have hne0 : K i ≠ 0 := by omega
      have hdiv0 : K i / 4 * 4 = 0 := by omega
      simp [DlfSummary.evalValWith, hlt4, hne0, hdiv0]
    · simp only [hlt4, ↓reduceIte, show (0 : ℤ) ≠ 1 by decide, Val.int.injEq]
      have hm := evW_mulLo_32 (bas := .s) (y := 4) ht143 (evW_const 4) (by have := hK_lt31 i; split_ifs <;> omega)
      rw [hm]; exact congrArg (fun z => some (Val.int z)) (by by_cases h0 : K i = 0 <;> simp [h0] <;> omega)
  -- Helper for remainder block `r ∈ {0, 1, 2}`
  have hrem_eval : ∀ (r : Nat) (hr : r < 3) (gCond g0 g1 g2 par slA slB w0 w1 w2 a0 a1 a2 : SymTerm)
      (sW sA sB sArr p0 bA bB : Nat),
      gCond = (if r = 0 then m_t429 else if r = 1 then m_t459 else m_t478) →
      (let xTerm := if r = 0 then m_t431 else if r = 1 then m_t460 else m_t479
       let qTerm := mkDiv3CvtData xTerm
       let stTerm := mkStage8 xTerm qTerm
       g0 = .app2 (.pbin .and) gCond (mkEq64 stTerm 0) ∧
       g1 = .app2 (.pbin .and) gCond (mkEq64 stTerm 8) ∧
       g2 = .app2 (.pbin .and) gCond (mkEq64 stTerm 16) ∧
       par = mkNotAnd1 qTerm) →
      slA = mkSlotOuter bA → slB = mkSlotOuter bB →
      (r < K i % 4 → slots.kvA i (K i / 4 * 4 + r) = bA + 512 + 67108864 * i ∧
                     slots.kvB i (K i / 4 * 4 + r) = bB + 512 + 67108864 * i) →
      let rR := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ [(0, i)]
        (tmaKvBlockT sW sA sB sArr p0 g0 g1 g2 par slA slB w0 w1 w2 a0 a1 a2)
      rR.1.flatMap rawActProj =
        (if r < K i % 4 then (tmaInner K slots i (K i / 4 * 4 + r)).map (·.1) else []) ∧
      rR.2.map (fun cp => cp.map (·.1)) =
        (if r < K i % 4 then (kvCopies K slots i (K i / 4 * 4 + r)).map (fun cp => cp.map (·.1)) else []) := by
    intro r hr gCond g0 g1 g2 par slA slB w0 w1 w2 a0 a1 a2 sW sA sB sArr p0 bA bB
      hgC ⟨hg0, hg1, hg2, hparEq⟩ hslA hslB hslots
    have egC : DlfSummary.evalValWith onCI true envI M₀ gCond = some (.int (if r < K i % 4 then 1 else 0)) := by
      rw [hgC]; interval_cases r <;> simpa using (by first | exact ht429 | exact ht459 | exact ht478)
    let xTerm := if r = 0 then m_t431 else if r = 1 then m_t460 else m_t479
    by_cases hact : r < K i % 4
    · have hne0 : K i ≠ 0 := by omega
      have hlt : K i / 4 * 4 + r < K i := by omega
      have hgLt : prefixSum K i + (K i / 4 * 4 + r) < 4294967296 :=
        Nat.lt_trans (prefixSum_add_lt hiN hlt) hprefLt
      have hxEv : DlfSummary.evalValWith onCI true envI M₀ xTerm =
          some (.int ((prefixSum K i + (K i / 4 * 4 + r) : ℕ) : ℤ)) := by
        have ht430' : DlfSummary.evalValWith onCI true envI M₀ m_t430 = some (.int ((K i / 4 * 4 : ℕ) : ℤ)) := by
          simpa [hne0] using ht430
        dsimp only [xTerm]
        interval_cases r
        · unfold m_t431; simpa [Nat.add_comm] using evW_add_32 (bas := .s) ht430' hc118I (by omega)
        · unfold m_t460; have h1 := evW_add_32 (bas := .s) (y := 1) ht430' (evW_const 1) (by have := hK_lt31 i; omega)
          simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118I (by omega)
        · unfold m_t479; have h1 := evW_add_32 (bas := .s) (y := 2) ht430' (evW_const 2) (by have := hK_lt31 i; omega)
          simpa [Nat.add_comm] using evW_add_32 (bas := .s) h1 hc118I (by omega)
      have ⟨hq, hst⟩ := evW_fastDiv3_cvtData hxEv hgLt
      have hblk := eval_tmaKvBlockT (env := envI) (M₀ := M₀) (act := true)
        (sW := sW) (sA := sA) (sB := sB) (sArr := sArr) (p0 := p0)
        (g0 := g0) (g1 := g1) (g2 := g2) (par := par) (slA := slA) (slB := slB)
        (w0 := w0) (w1 := w1) (w2 := w2) (a0 := a0) (a1 := a1) (a2 := a2)
        (s := (prefixSum K i + (K i / 4 * 4 + r)) % 3)
        (parV := parNat ((((prefixSum K i + (K i / 4 * 4 + r)) / 3 : ℕ) : ℤ) - 1))
        (slAV := slots.kvA i (K i / 4 * 4 + r)) (slBV := slots.kvB i (K i / 4 * 4 + r))
        (Nat.mod_lt _ (by decide)) (by unfold parNat; omega)
        (by rw [hg0]; unfold mkEq64; have h := evW_pand egC (evW_setp_eq_s64 (y := 0) hst (evW_const 0) (by omega) (by decide))
            simpa [hact, show ((prefixSum K i + (K i / 4 * 4 + r)) % 3) * 8 = 0 ↔ (prefixSum K i + (K i / 4 * 4 + r)) % 3 = 0 by omega] using evalIntExt_of_evW h)
        (by rw [hg1]; unfold mkEq64; have h := evW_pand egC (evW_setp_eq_s64 (y := 8) hst (evW_const 8) (by omega) (by decide))
            simpa [hact, show ((prefixSum K i + (K i / 4 * 4 + r)) % 3) * 8 = 8 ↔ (prefixSum K i + (K i / 4 * 4 + r)) % 3 = 1 by omega] using evalIntExt_of_evW h)
        (by rw [hg2]; unfold mkEq64; have h := evW_pand egC (evW_setp_eq_s64 (y := 16) hst (evW_const 16) (by omega) (by decide))
            simpa [hact, show ((prefixSum K i + (K i / 4 * 4 + r)) % 3) * 8 = 16 ↔ (prefixSum K i + (K i / 4 * 4 + r)) % 3 = 2 by omega] using evalIntExt_of_evW h)
        (fun _ => by rw [hparEq]; unfold mkNotAnd1; exact evalIntExt_of_evW (evW_not_and1_u32 hq (by omega)))
        (fun _ => by rw [hslA, (hslots hact).1]; exact eslotOuter bA)
        (fun _ => by rw [hslB, (hslots hact).2]; exact eslotOuter bB)
        (eb192 [(0, i)]) (eb320 [(0, i)]) 512 [(0, i)] rfl
      simpa [hact, tmaInner, kvCopies] using hblk
    · -- Inactive (`¬ r < K i % 4`): `gCond = 0`, `xTerm` still evaluates mod `2^32` to some `v < 2^32`
      have hxSome : ∃ v : ℕ, v < 2 ^ 32 ∧ DlfSummary.evalValWith onCI true envI M₀ xTerm = some (.int v) := by
        dsimp only [xTerm]
        interval_cases r
        · simp only [↓reduceIte]; unfold m_t431
          have h := evW_add_32_mod (bas := .s) ht430 hc118I
          refine ⟨(((if K i = 0 then 4 else K i / 4 * 4 : ℕ) + prefixSum K i : ℤ) % 2 ^ 32).toNat, ?_, ?_⟩
          · omega
          · rw [h]; exact congrArg (fun z => some (Val.int z)) (by omega)
        · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; unfold m_t460
          have h1 := evW_add_32_mod (bas := .s) ht430 (evW_const 1)
          have h2 := evW_add_32_mod (bas := .s) h1 hc118I
          refine ⟨(((((if K i = 0 then 4 else K i / 4 * 4 : ℕ) + 1 : ℤ) % 2 ^ 32 + prefixSum K i : ℤ)) % 2 ^ 32).toNat, ?_, ?_⟩
          · omega
          · rw [h2]; exact congrArg (fun z => some (Val.int z)) (by omega)
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; unfold m_t479
          have h1 := evW_add_32_mod (bas := .s) ht430 (evW_const 2)
          have h2 := evW_add_32_mod (bas := .s) h1 hc118I
          refine ⟨(((((if K i = 0 then 4 else K i / 4 * 4 : ℕ) + 2 : ℤ) % 2 ^ 32 + prefixSum K i : ℤ)) % 2 ^ 32).toNat, ?_, ?_⟩
          · omega
          · rw [h2]; exact congrArg (fun z => some (Val.int z)) (by omega)
      obtain ⟨v, hvLt, hvEq⟩ := hxSome
      obtain ⟨s, hs3, hst⟩ := evW_fastDiv3_cvtData_any (a := xTerm) (x := v) hvEq hvLt
      have hblk := eval_tmaKvBlockT (env := envI) (M₀ := M₀) (act := false)
        (sW := sW) (sA := sA) (sB := sB) (sArr := sArr) (p0 := p0)
        (g0 := g0) (g1 := g1) (g2 := g2) (par := par) (slA := slA) (slB := slB)
        (w0 := w0) (w1 := w1) (w2 := w2) (a0 := a0) (a1 := a1) (a2 := a2)
        (s := 0) (parV := 0) (slAV := 0) (slBV := 0) (by decide) (by decide)
        (by rw [hg0]; unfold mkEq64; have h := evW_pand egC (evW_setp_eq_s64 (y := 0) hst (evW_const 0) (by omega) (by decide))
            simpa [hact] using evalIntExt_of_evW h)
        (by rw [hg1]; unfold mkEq64; have h := evW_pand egC (evW_setp_eq_s64 (y := 8) hst (evW_const 8) (by omega) (by decide))
            simpa [hact] using evalIntExt_of_evW h)
        (by rw [hg2]; unfold mkEq64; have h := evW_pand egC (evW_setp_eq_s64 (y := 16) hst (evW_const 16) (by omega) (by decide))
            simpa [hact] using evalIntExt_of_evW h)
        (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (eb192 [(0, i)]) (eb320 [(0, i)]) 512 [(0, i)] rfl
      simpa [hact] using hblk
  have hrem0 := hrem_eval 0 (by decide) m_t429 m_t434 m_t441 m_t446 m_t435
    (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 314 325 329 331 13 332800 336896
    rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ => by dsimp only [slots, mkMqaSlots, mqaKvSlotA, mqaKvSlotB]; simp)
  have hrem1 := hrem_eval 1 (by decide) m_t459 m_t463 m_t467 m_t470 m_t464
    (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 346 355 359 360 25 363520 367616
    rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ => by dsimp only [slots, mkMqaSlots, mqaKvSlotA, mqaKvSlotB]; simp)
  have hrem2 := hrem_eval 2 (by decide) m_t478 m_t482 m_t484 m_t485 m_t483
    (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 376 387 391 393 37 396288 400384
    rfl ⟨rfl, rfl, rfl, rfl⟩ rfl rfl (fun _ => by dsimp only [slots, mkMqaSlots, mqaKvSlotA, mqaKvSlotB]; simp)
  -- Assemble the inner KV loop + 3 remainder blocks via `flatMap_range_div4_mod4`!
  have hkv_all :
      let rKV := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ [(0, i)]
        ([.loop 1 185 12 m_t139 m_t143 th1 (
          tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
          tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
          tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
          tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)] ++
         tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
         tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
         tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)
      rKV.1.flatMap rawActProj = ((List.range (K i)).flatMap (tmaInner K slots i)).map (·.1) ∧
      rKV.2.map (fun cp => cp.map (·.1)) = ((List.range (K i)).flatMap (kvCopies K slots i)).map (fun cp => cp.map (·.1)) := by
    have h4eq :
        let rL := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ [(0, i)]
          [.loop 1 185 12 m_t139 m_t143 th1 (
            tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
            tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
            tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
            tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)]
        rL.1.flatMap rawActProj =
          ((List.range (K i / 4)).flatMap fun q =>
            (tmaInner K slots i (4 * q)).map (·.1) ++ (tmaInner K slots i (4 * q + 1)).map (·.1) ++
            (tmaInner K slots i (4 * q + 2)).map (·.1) ++ (tmaInner K slots i (4 * q + 3)).map (·.1)) ∧
        rL.2.map (fun cp => cp.map (·.1)) =
          ((List.range (K i / 4)).flatMap fun q =>
            (kvCopies K slots i (4 * q)).map (fun cp => cp.map (·.1)) ++
            (kvCopies K slots i (4 * q + 1)).map (fun cp => cp.map (·.1)) ++
            (kvCopies K slots i (4 * q + 2)).map (fun cp => cp.map (·.1)) ++
            (kvCopies K slots i (4 * q + 3)).map (fun cp => cp.map (·.1))) := by
      by_cases h4 : 4 ≤ K i
      · dsimp only
        rw [evalItemsExtRV.eq_3]
        simp only [evalItemsExtRV.eq_1, show iterListEnv env [(0, i)] = envI from rfl,
          et139, et143, h4, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true,
          Option.getD_some, Int.toNat_natCast,
          List.nil_append, List.append_nil, foldl_pair_append_eq_flatMap,
          flatMap_flatMap_eq, List.map_flatMap]
        refine ⟨List.flatMap_congr fun q hq => by simpa [List.map_append] using (h4x_iter q hq).1,
                List.flatMap_congr fun q hq => by simpa [List.map_append] using (h4x_iter q hq).2⟩
      · have hq0 : K i / 4 = 0 := by omega
        dsimp only
        rw [evalItemsExtRV.eq_3]
        simp [evalItemsExtRV.eq_1, show iterListEnv env [(0, i)] = envI from rfl, et139, h4, hq0]
    simp only [evalItemsExtRV_append, List.flatMap_append, List.map_append,
      h4eq.1, h4eq.2, hrem0.1, hrem0.2, hrem1.1, hrem1.2, hrem2.1, hrem2.2, Nat.add_zero]
    refine ⟨?_, ?_⟩
    · rw [List.map_flatMap]
      exact flatMap_range_div4_mod4 (fun k => (tmaInner K slots i k).map (·.1)) (K i)
    · rw [List.map_flatMap]
      exact flatMap_range_div4_mod4 (fun k => (kvCopies K slots i k).map (fun cp => cp.map (·.1))) (K i)
  -- Now combine the Q wait/prefetch ops (items 0..11) with `hkv_all`
  have hsplit :
      ([.op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
        .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
        .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
        .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
        .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
        .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
        .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
        .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
        .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
        .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
        .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
        .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
        .loop 1 185 12 m_t139 m_t143 th1 (
          tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
          tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
          tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
          tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)] ++
        tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
        tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
        tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2) =
      [.op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
       .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
       .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
       .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
       .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
       .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
       .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
       .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
       .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
       .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
       .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
       .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2] ++
      ([.loop 1 185 12 m_t139 m_t143 th1 (
          tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
          tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
          tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
          tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)] ++
       tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
       tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
       tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2) :=
    rfl
  rw [hsplit, evalItemsExtRV_append, List.flatMap_append, List.map_append, hkv_all.1, hkv_all.2]
  have hparQ : ((parNat ((((i + 1) / 3 : ℕ) : ℤ) - 1) : ℤ) % 2).toNat =
      parNat ((((i + 1) / 3 : ℕ) : ℤ) - 1) := by unfold parNat; omega
  have hparQ' : ((parNat (((i : ℤ) + 1) / 3 - 1) : ℤ) % 2).toNat =
      parNat (((i : ℤ) + 1) / 3 - 1) := by unfold parNat; omega
  have hdivQ : (((i + 1) / 3 : ℕ) : ℤ) = ((i : ℤ) + 1) / 3 := by omega
  have hmodQ : (i + 1) % 3 = 0 ∨ (i + 1) % 3 = 1 ∨ (i + 1) % 3 = 2 := by omega
  have hqA : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (mkSlotOuter 171008) =
      some ((171520 + 67108864 * i : ℕ) : ℤ) := eslotOuter 171008
  have hqB : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (mkSlotOuter 176128) =
      some ((176640 + 67108864 * i : ℕ) : ℤ) := eslotOuter 176128
  have ec1I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.const 1) = some 1 := ec1 [(0, i)]
  have eb64I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 64)) = some 16384 := eb64 [(0, i)]
  have eb448I : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce envI M₀ (.var (.tmapBytes 448)) = some 512 := eb448 [(0, i)]
  have htnA : ((171520 : ℤ) + 67108864 * (i : ℤ)).toNat = 171520 + 67108864 * i := by omega
  have htnB : ((176640 : ℤ) + 67108864 * (i : ℤ)).toNat = 176640 + 67108864 * i := by omega
  by_cases hj : i + 1 < N <;> rcases hmodQ with hm | hm | hm <;>
    (simp [evalItemsExtRV, show iterListEnv env [(0, i)] = envI from rfl,
      et117, et119, et120, et118, et122, et131, et134, m_t124, m_t137, hqA, hqB,
      eb64I, eb448I, ec1I, htnA, htnB, hj, hm, hparQ, hparQ', hdivQ, rawActProj,
      tmaOuter, outerCopies, oQEmpty, oQFull, oCopySlot, slots, mkMqaSlots]; try exact ⟨rfl, rfl⟩)

private theorem evalTmaLeaderRV_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132)
    (th0 th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
     u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
     u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
     r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
     r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 : SymTerm) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let hK : ∀ j < N, K j < 4294967296 := fun j _ => by
      have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
    let slots := mkMqaSlots N K hK
    let env := rvThreadEnv rv L cid 512
    let r := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ []
      (tmaLeaderItemsT th0 th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
        u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
        u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
        r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
        r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)
    (DlfSummary.numberRawActs r.1).1.map (·.1) = (tmaLeaderProg N K slots).map (·.1) ∧
    r.2.map (fun cp => cp.map (·.1)) = (allCopies N K slots).map (fun cp => cp.map (·.1)) ∧
    (512 = 0 → ∀ p ∈ (DlfSummary.numberRawActs r.1).2, p.1 % 5 = 4) := by
  dsimp only
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt : ∀ j < N, K j < 4294967296 := fun j _ => by
    have := mqaK_le F.hValid cid.x j; have := hSafe.2.2; dsimp only [K]; omega
  set slots := mkMqaSlots N K hK_lt
  obtain ⟨m64, hm64, hb64⟩ := F.htmap64
  obtain ⟨m448, hm448, hb448⟩ := F.htmap448
  set env := rvThreadEnv rv L cid 512
  have ec1_0 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.const 1) = some 1 :=
    evalIntExt_of_evW rfl
  have e014 := evW_t0_t1_t4 (onC := DlfSummary.evalCarried summary.carriedFolds env M₀) (allowR := true) (M₀ := M₀)
    (by simpa [iterListEnv_nil] using envBase_rv (rv := rv) (cid := cid) (t := 512) F []) hSafe hcid
  have et1 := evalIntExt_of_evW e014.2.1
  have et4 : 0 < N → DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ m_t4 = some (N : ℤ) :=
    fun h => evalIntExt_of_evW (e014.2.2 h)
  rw [numberRawActs_map_fst]
  have eb64 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 64)) = some 16384 :=
    fun iters => evalIntExt_tmapBytes hm64 hb64
  have eb64_0 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      env M₀ (.var (.tmapBytes 64)) = some 16384 := by
    simpa [iterListEnv_nil] using eb64 []
  have eb448 : ∀ iters, DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      (iterListEnv env iters) M₀ (.var (.tmapBytes 448)) = some 512 :=
    fun iters => evalIntExt_tmapBytes hm448 hb448
  have eb448_0 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
      env M₀ (.var (.tmapBytes 448)) = some 512 := by
    simpa [iterListEnv_nil] using eb448 []
  have esq0A : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀
      (.app2 (.zbin .add .int) (.const 97280) (.var .tid)) = some ((97280 + 512 : ℕ) : ℤ) := by
    apply evalIntExt_of_evW
    have htid : DlfSummary.evalValWith (DlfSummary.evalCarried summary.carriedFolds env M₀) true env M₀ (.var .tid) = some (.int 512) := by
      simp [DlfSummary.evalValWith, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
    simpa using evW_zadd (evW_const 97280) htid
  have esq0B : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀
      (.app2 (.zbin .add .int) (.const 101376) (.var .tid)) = some ((101376 + 512 : ℕ) : ℤ) := by
    apply evalIntExt_of_evW
    have htid : DlfSummary.evalValWith (DlfSummary.evalCarried summary.carriedFolds env M₀) true env M₀ (.var .tid) = some (.int 512) := by
      simp [DlfSummary.evalValWith, env, rvThreadEnv, withRunVal, cutThreadEnv, withCutVal, threadEnv]
    simpa using evW_zadd (evW_const 101376) htid
  have htmaOuter := evalTmaOuterRV_match (rv := rv) F hSafe hcid
    th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
    u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
    u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
    r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
    r2w0 r2w1 r2w2 r2a0 r2a1 r2a2
  -- Assemble complete TMA leader program (split prefix + outer loop so `evalItemsExtRV` never unfolds into loop body)
  have hsplitTma :
      tmaLeaderItemsT th0 th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
        u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
        u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
        r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
        r2w0 r2w1 r2w2 r2a0 r2a1 r2a2 =
      [.op 19 0 (.const 1) (.warpCollective 9 4294967295) (.const 0),
       .op 32 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
       .op 37 2 (.const 1) (.warpCollective 9 4294967295) (.const 0),
       .op 71 15 (.const 1) (.barSyncAt 0 640) (.const 0),
       .op 83 16 (.const 1) (.warpCollective 9 4294967295) (.const 0),
       .op 95 17 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 97280) (.var .tid)) (.var (.tmapBytes 64))) (.const 0),
       .op 99 18 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 101376) (.var .tid)) (.var (.tmapBytes 448))) (.const 0),
       .op 101 19 m_t1 (.mbarArrive 152064 (.const 1) (.const 16896)) (.const 0),
       .op 103 20 (.const 1) (.warpCollective 9 4294967295) (.const 0)] ++
      [.loop 0 118 21 m_t1 m_t4 th0 ([
        .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
        .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
        .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
        .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
        .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
        .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
        .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
        .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
        .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
        .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
        .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
        .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
        .loop 1 185 12 m_t139 m_t143 th1 (
          tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
          tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
          tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
          tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
      ] ++
        tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
        tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
        tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)] := rfl
  have hloopTma :
      let rL := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ []
        [.loop 0 118 21 m_t1 m_t4 th0 ([
          .op 155 0 m_t117 (.mbarWaitParity 152088 m_t118) nWQ0,
          .op 155 1 m_t119 (.mbarWaitParity 152096 m_t118) nWQ1,
          .op 155 2 m_t120 (.mbarWaitParity 152104 m_t118) nWQ2,
          .op 167 3 m_t122 (.tmaLoadAt 152064 m_t124 (.var (.tmapBytes 64))) nQ0,
          .op 167 4 m_t131 (.tmaLoadAt 152072 m_t124 (.var (.tmapBytes 64))) nQ1,
          .op 167 5 m_t134 (.tmaLoadAt 152080 m_t124 (.var (.tmapBytes 64))) nQ2,
          .op 172 6 m_t122 (.tmaLoadAt 152064 m_t137 (.var (.tmapBytes 448))) nQ0,
          .op 172 7 m_t131 (.tmaLoadAt 152072 m_t137 (.var (.tmapBytes 448))) nQ1,
          .op 172 8 m_t134 (.tmaLoadAt 152080 m_t137 (.var (.tmapBytes 448))) nQ2,
          .op 174 9 m_t122 (.mbarArrive 152064 (.const 1) (.const 16896)) nQ0,
          .op 174 10 m_t131 (.mbarArrive 152072 (.const 1) (.const 16896)) nQ1,
          .op 174 11 m_t134 (.mbarArrive 152080 (.const 1) (.const 16896)) nQ2,
          .loop 1 185 12 m_t139 m_t143 th1 (
            tmaKvBlockT 198 208 212 214 0 m_t150 m_t286 m_t327 m_t151 (mkSlotInner 212992) (mkSlotInner 217088) u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 ++
            tmaKvBlockT 227 236 240 241 12 m_t384 m_t388 m_t391 m_t385 (mkSlotInner 241664) (mkSlotInner 245760) u1w0 u1w1 u1w2 u1a0 u1a1 u1a2 ++
            tmaKvBlockT 254 263 267 268 24 m_t402 m_t406 m_t409 m_t403 (mkSlotInner 269312) (mkSlotInner 273408) u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 ++
            tmaKvBlockT 281 290 294 295 36 m_t420 m_t422 m_t423 m_t421 (mkSlotInner 296960) (mkSlotInner 301056) u3w0 u3w1 u3w2 u3a0 u3a1 u3a2)
        ] ++
          tmaKvBlockT 314 325 329 331 13 m_t434 m_t441 m_t446 m_t435 (mkSlotOuter 332800) (mkSlotOuter 336896) r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 ++
          tmaKvBlockT 346 355 359 360 25 m_t463 m_t467 m_t470 m_t464 (mkSlotOuter 363520) (mkSlotOuter 367616) r1w0 r1w1 r1w2 r1a0 r1a1 r1a2 ++
          tmaKvBlockT 376 387 391 393 37 m_t482 m_t484 m_t485 m_t483 (mkSlotOuter 396288) (mkSlotOuter 400384) r2w0 r2w1 r2w2 r2a0 r2a1 r2a2)]
      rL.1.flatMap rawActProj = ((List.range N).flatMap (tmaOuter N K slots)).map (·.1) ∧
      rL.2.map (fun cp => cp.map (·.1)) = ((List.range N).flatMap (outerCopies N K slots)).map (fun cp => cp.map (·.1)) := by
    by_cases hN0 : 0 < N
    · have et4' := et4 hN0
      have hN0' : 0 < mqaN sz.Sq cid.x := hN0
      dsimp only
      rw [evalItemsExtRV.eq_3]
      simp only [evalItemsExtRV.eq_1, iterListEnv_nil, et1, et4', hN0, hN0', ↓reduceIte,
        bne_self_eq_false, Bool.false_eq_true, Option.getD_some, Int.toNat_natCast,
        List.nil_append, List.append_nil, foldl_pair_append_eq_flatMap,
        flatMap_flatMap_eq, List.map_flatMap]
      exact ⟨List.flatMap_congr fun i hi => (htmaOuter i hi).1,
             List.flatMap_congr fun i hi => (htmaOuter i hi).2⟩
    · have hNeq0 : N = 0 := by omega
      have hN0' : ¬0 < mqaN sz.Sq cid.x := hN0
      dsimp only
      rw [evalItemsExtRV.eq_3]
      simp [evalItemsExtRV.eq_1, iterListEnv_nil, et1, hN0, hN0', hNeq0]
  have hpreTma :
      let rP := evalItemsExtRV summary.carriedFolds summary.hasIntReduce 512 env M₀ []
        [.op 19 0 (.const 1) (.warpCollective 9 4294967295) (.const 0),
         .op 32 1 (.const 1) (.warpCollective 10 4294967295) (.const 0),
         .op 37 2 (.const 1) (.warpCollective 9 4294967295) (.const 0),
         .op 71 15 (.const 1) (.barSyncAt 0 640) (.const 0),
         .op 83 16 (.const 1) (.warpCollective 9 4294967295) (.const 0),
         .op 95 17 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 97280) (.var .tid)) (.var (.tmapBytes 64))) (.const 0),
         .op 99 18 m_t1 (.tmaLoadAt 152064 (.app2 (.zbin .add .int) (.const 101376) (.var .tid)) (.var (.tmapBytes 448))) (.const 0),
         .op 101 19 m_t1 (.mbarArrive 152064 (.const 1) (.const 16896)) (.const 0),
         .op 103 20 (.const 1) (.warpCollective 9 4294967295) (.const 0)]
      rP.1.flatMap rawActProj =
        (mkWarpSync 16 0 10 ++ mkWarpSync 16 1 20 ++ mkWarpSync 16 2 30 ++ mkBar0 ++ mkWarpSync 16 3 60 ++
         ((if 0 < N then [(.contrib (oCopySlot slots.q0A) 1, 0, 70),
                          (.contrib (oCopySlot slots.q0B) 1, 0, 71),
                          (.contrib (oQFull 0) 1, 0, 72)] else []) : List RAct) ++
         mkWarpSync 16 4 80).map (·.1) ∧
      rP.2.map (fun cp => cp.map (·.1)) =
        ((if 0 < N then
          [[(.waitParity (oCopySlot slots.q0A) 0, 0, 73), (.contrib (oQFull 0) 16384, 0, 75)],
           [(.waitParity (oCopySlot slots.q0B) 0, 0, 74), (.contrib (oQFull 0) 512, 0, 76)]]
         else []) : List (List RAct)).map (fun cp => cp.map (·.1)) := by
    by_cases hN0 : 0 < N
    · have hN0' : 0 < mqaN sz.Sq cid.x := hN0
      simp [evalItemsExtRV, iterListEnv_nil, ec1_0, et1, hN0, hN0',
        esq0A, esq0B, eb64_0, eb448_0, ifwb_9, ifwb_10,
        mkWarpSync, mkBar0, oWarp, oBar0, oQFull, oCopySlot, slots, mkMqaSlots, rawActProj]
    · have hN0' : ¬0 < mqaN sz.Sq cid.x := hN0
      simp [evalItemsExtRV, iterListEnv_nil, ec1_0, et1, hN0, hN0',
        ifwb_9, ifwb_10, mkWarpSync, mkBar0, oWarp, oBar0, rawActProj]
  rw [hsplitTma, evalItemsExtRV_append]
  refine ⟨?_, ?_, fun h => by omega⟩
  · rw [List.flatMap_append, hpreTma.1, hloopTma.1]
    simp only [tmaLeaderProg, List.map_append, List.append_assoc]; rfl
  · rw [List.map_append, hpreTma.2, hloopTma.2]
    simp only [allCopies, List.map_append]; rfl

private theorem evalCtaThreadRV_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {inp : MqaLogitsIn 𝕜 sz.Sq sz.H sz.D sz.Skv} {rv : RunVal 𝕜} {cid : Dim3}
    (F : DlfPreFacts L M₀ sz inp) (hSafe : SafeMqaLaunch sz) (hcid : cid.x < 132) :
    let N := mqaN sz.Sq cid.x
    let K := mqaK inp cid.x
    let hK : ∀ i < N, K i < 4294967296 := fun i hi => by
      have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
    let slots := mkMqaSlots N K hK
    ∀ t < 640,
      let res := summary.evalCtaThreadRV L cid M₀ rv t
      res.1.1.map (·.1) = (ctaProgR N K slots t).map (·.1) ∧
      res.2.map (fun cp => cp.map (·.1)) =
        (if t = 512 then allCopies N K slots else []).map (fun cp => cp.map (·.1)) ∧
      (t = 0 → ∀ p ∈ res.1.2, p.1 % 5 = 4) := by
  dsimp only
  set N := mqaN sz.Sq cid.x
  set K := mqaK inp cid.x
  have hK_lt : ∀ i < N, K i < 4294967296 := fun i hi => by
    have := mqaK_le F.hValid cid.x i; have := hSafe.2.2; dsimp only [K]; omega
  set slots := mkMqaSlots N K hK_lt
  intro t ht
  unfold DlfSummary.evalCtaThreadRV
  rw [summary_groups_find t ht]
  dsimp only
  set env := rvThreadEnv rv L cid t
  have ec1_0 : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce env M₀ (.const 1) = some 1 :=
    evalIntExt_of_evW rfl
  -- Dispatch on the 7 thread groups
  by_cases h128 : t < 128
  · obtain ⟨th0, th1, nQ0, nQ1, nQ2, nKV0, nKV1, nKV2, nKVE0, nKVE1, nKVE2, nQE0, nQE1, nQE2, hEq⟩ :=
      group_items_match 0 (by decide)
    simp only [h128, show t < 512 by omega, show t ≠ 512 by omega, ↓reduceIte, ctaProgR, hEq]
    have hr := evalMathThreadRV_match (rv := rv) F hSafe hcid t 0 (by omega) (by omega) th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
    simpa [show t / 128 = 0 by omega] using hr
  · by_cases h256 : t < 256
    · obtain ⟨th0, th1, nQ0, nQ1, nQ2, nKV0, nKV1, nKV2, nKVE0, nKVE1, nKVE2, nQE0, nQE1, nQE2, hEq⟩ :=
        group_items_match 1 (by decide)
      simp only [h128, h256, show t < 512 by omega, show t ≠ 512 by omega, ↓reduceIte, ctaProgR, hEq]
      have hr := evalMathThreadRV_match (rv := rv) F hSafe hcid t 1 (by omega) (by omega) th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
      simpa [show t / 128 = 1 by omega] using hr
    · by_cases h384 : t < 384
      · obtain ⟨th0, th1, nQ0, nQ1, nQ2, nKV0, nKV1, nKV2, nKVE0, nKVE1, nKVE2, nQE0, nQE1, nQE2, hEq⟩ :=
          group_items_match 2 (by decide)
        simp only [h128, h256, h384, show t < 512 by omega, show t ≠ 512 by omega, ↓reduceIte, ctaProgR, hEq]
        have hr := evalMathThreadRV_match (rv := rv) F hSafe hcid t 2 (by omega) (by omega) th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
        simpa [show t / 128 = 2 by omega] using hr
      · by_cases h512 : t < 512
        · obtain ⟨th0, th1, nQ0, nQ1, nQ2, nKV0, nKV1, nKV2, nKVE0, nKVE1, nKVE2, nQE0, nQE1, nQE2, hEq⟩ :=
            group_items_match 3 (by decide)
          simp only [h128, h256, h384, h512, show t ≠ 512 by omega, ↓reduceIte, ctaProgR, hEq]
          have hr := evalMathThreadRV_match (rv := rv) F hSafe hcid t 3 (by omega) h512 th0 th1 nQ0 nQ1 nQ2 nKV0 nKV1 nKV2 nKVE0 nKVE1 nKVE2 nQE0 nQE1 nQE2
          simpa [show t / 128 = 3 by omega] using hr
        · by_cases h512eq : t = 512
          · subst h512eq
            obtain ⟨th0, th1, nWQ0, nWQ1, nWQ2, nQ0, nQ1, nQ2,
              u0w0, u0w1, u0w2, u0a0, u0a1, u0a2, u1w0, u1w1, u1w2, u1a0, u1a1, u1a2,
              u2w0, u2w1, u2w2, u2a0, u2a1, u2a2, u3w0, u3w1, u3w2, u3a0, u3a1, u3a2,
              r0w0, r0w1, r0w2, r0a0, r0a1, r0a2, r1w0, r1w1, r1w2, r1a0, r1a1, r1a2,
              r2w0, r2w1, r2w2, r2a0, r2a1, r2a2, hEq⟩ := group_items_match 4 (by decide)
            simp only [h128, h256, h384, h512, ↓reduceIte, ctaProgR, hEq]
            exact evalTmaLeaderRV_match (rv := rv) F hSafe hcid
              th0 th1 nWQ0 nWQ1 nWQ2 nQ0 nQ1 nQ2
              u0w0 u0w1 u0w2 u0a0 u0a1 u0a2 u1w0 u1w1 u1w2 u1a0 u1a1 u1a2
              u2w0 u2w1 u2w2 u2a0 u2a1 u2a2 u3w0 u3w1 u3w2 u3a0 u3a1 u3a2
              r0w0 r0w1 r0w2 r0a0 r0a1 r0a2 r1w0 r1w1 r1w2 r1a0 r1a1 r1a2
              r2w0 r2w1 r2w2 r2a0 r2a1 r2a2
          · by_cases h544 : t < 544
            · -- TMA0 followers (`513 ≤ t < 544`)
              have hEq : (summary.groups[5]'(by decide)).items = tma0FollowItemsT := group_items_match 5 (by decide)
              have hw16 : t / 32 = 16 := by omega
              simp only [h128, h256, h384, h512, h512eq, h544, ↓reduceIte, ctaProgR, hEq, tma0FollowItemsT]
              rw [numberRawActs_map_fst]
              simp [evalItemsExtRV, iterListEnv_nil, ec1_0, ifwb_9, ifwb_10, hw16,
                show t ≠ 0 by omega, rawActProj, tma0FollowProg, mkWarpSync, mkBar0, oWarp, oBar0]
            · -- Idle TMA warps (`544 ≤ t < 640`)
              have hEq : (summary.groups[6]'(by decide)).items = tmaOtherItemsT := group_items_match 6 (by decide)
              simp only [h128, h256, h384, h512, h512eq, h544, ↓reduceIte, ctaProgR, hEq, tmaOtherItemsT]
              rw [numberRawActs_map_fst]
              simp [evalItemsExtRV, iterListEnv_nil, ec1_0, ifwb_10,
                show t ≠ 0 by omega, rawActProj, tmaOtherProg, mkWarpSync, mkBar0, oWarp, oBar0]

/-! ## 7. Transport to `summary.syncModelRV` & Master DLF Certificate -/

theorem flatMap_range640_tma512 {α : Type} (c512 : List α) :
    (List.range 640).flatMap (fun t => if t = 512 then c512 else []) = c512 := by
  have hsplit : ∀ a b : ℕ,
      (List.range (a + b)).flatMap (fun t => if t = 512 then c512 else []) =
      (List.range a).flatMap (fun t => if t = 512 then c512 else []) ++
      (List.range b).flatMap (fun j => if a + j = 512 then c512 else []) := by
    intro a b; rw [List.range_add, List.flatMap_append, List.flatMap_map]
  have hzero : ∀ a b : ℕ, (∀ j < b, a + j ≠ 512) →
      (List.range b).flatMap (fun j => if a + j = 512 then c512 else []) = [] := by
    intro a b hall; rw [List.flatMap_eq_nil_iff]; intro j hj; simp [hall j (List.mem_range.mp hj)]
  rw [show (640 : ℕ) = 512 + 1 + 127 by decide, hsplit, hsplit]
  rw [show (List.range 512).flatMap (fun t => if t = 512 then c512 else []) = [] by
        simpa using hzero 0 512 (fun j hj => by omega),
      hzero 513 127 (fun j hj => by omega)]
  simp

private theorem summary_objects_need_eq (o : Nat) :
    match summary.objects.find? (·.objId == o) with
    | some ob =>
      ob.periodicNeeds = [] ∧ ob.roundNeeds = [] ∧
      ∃ c : ℕ, ob.need = .const (OfNat.ofNat c) ∧ 0 < c ∧ c = mqa2Need o 0
    | none =>
      o ≠ oBar0 ∧
      (∀ s < 3, o ≠ oQFull s ∧ o ≠ oQEmpty s ∧ o ≠ oKVFull s ∧ o ≠ oKVEmpty s) := by
  by_cases h : o ∈ ([760320, 760360, 760400, 760440, 760480, 760520,
      760560, 760600, 760640, 760680, 760720, 760760, 1] : List ℕ)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, _, rfl, by decide, by decide⟩
  · have hnone : summary.objects.find? (·.objId == o) = none := by
      rw [List.find?_eq_none]
      intro ob hob
      simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hob
      rcases hob with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [beq_iff_eq]; intro heq; exact h (by simp [heq]))
    rw [hnone]
    refine ⟨fun heq => by subst heq; exact h (by decide), fun s hs => ?_⟩
    interval_cases s <;>
      exact ⟨fun heq => by subst heq; exact h (by decide),
             fun heq => by subst heq; exact h (by decide),
             fun heq => by subst heq; exact h (by decide),
             fun heq => by subst heq; exact h (by decide)⟩

/-- Exact `SyncPlan` correspondence & 6-condition certification for `sm90_fp8_mqa_logits`
(`eaf9e9d8fe`) over `summary.syncModelRV L cid M₀ rv`, exposed for DRF reuse. -/
theorem mqa_dlf_plan_match {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : (memSpec (𝕜 := 𝕜)).Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {rv : RunVal 𝕜} {cid : Dim3}
    (hSafe : SafeMqaDlfRun L M₀ sz i rv)
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L) (_hM : MemIntFits M₀)
    (_hSpec : (memSpec (𝕜 := 𝕜)).Specialized L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hcid : cid.x < L.nctaid.x ∧ cid.y < L.nctaid.y ∧ cid.z < L.nctaid.z) :
    let F := extract_pre_facts hL hSafe.1 hpre
    let N := mqaN sz.Sq cid.x
    let K := mqaK i cid.x
    let hK : ∀ j < N, K j < 4294967296 := fun j _ => by
      have := mqaK_le F.hValid cid.x j; have := hSafe.2.2.2; dsimp only [K]; omega
    let slots := mkMqaSlots N K hK
    ∃ hT_size : summary.numSyncThreadsRV L cid M₀ rv = (allThreadsR N K slots).size,
      let P : SyncPlan (summary.numSyncThreadsRV L cid M₀ rv) :=
        { num := fun e => (mqa2Plan N K slots).num (⟨e.1.1, hT_size ▸ e.1.2⟩, e.2)
          phases := (mqa2Plan N K slots).phases }
      let M := summary.syncModelRV L cid M₀ rv
      M.Exact P ∧ M.Enough P ∧ M.NoEarlyArrival P ∧
      M.NoLapping P ∧ M.NoCircularWait P ∧ M.WellNumbered P := by
  dsimp only
  have F := extract_pre_facts hL hSafe.1 hpre
  have hcidX : cid.x < 132 := by rw [F.hgx] at hcid; exact hcid.1
  set N := mqaN sz.Sq cid.x
  set K := mqaK i cid.x
  have hK_lt : ∀ j < N, K j < 4294967296 := fun j hj => by
    have := mqaK_le F.hValid cid.x j; have := hSafe.2.2.2; dsimp only [K]; omega
  set slots := mkMqaSlots N K hK_lt
  have hmatch := evalCtaThreadRV_match (rv := rv) (cid := cid) F hSafe.2 hcidX
  set ths := summary.allEvaluatedThreadsRV L cid M₀ rv
  set ths2 := allThreadsR N K slots
  have hlist_map : ths.toList.map (fun xs => xs.map (·.1)) = ths2.toList.map (fun xs => xs.map (·.1)) := by
    dsimp only [ths, ths2, DlfSummary.allEvaluatedThreadsRV, allThreadsR]
    have hntid : summary.ntid = 640 := rfl
    rw [hntid, List.map_append, List.map_append]
    congr 1
    · simp only [List.map_map]
      apply List.map_congr_left
      intro t ht
      exact (hmatch t (List.mem_range.mp ht)).1
    · rw [List.map_flatMap, List.flatMap_map]
      have hfm : (List.range 640).flatMap (fun t => (summary.evalCtaThreadRV L cid M₀ rv t).2.map (fun cp => cp.map (·.1))) =
          (List.range 640).flatMap (fun t =>
            if t = 512 then (allCopies N K slots).map (fun cp => cp.map (·.1)) else []) := by
        apply List.flatMap_congr
        intro t ht
        have h2 := (hmatch t (List.mem_range.mp ht)).2.1
        split_ifs at h2 ⊢ <;> simpa using h2
      rw [hfm, flatMap_range640_tma512]
  have hT_size : summary.numSyncThreadsRV L cid M₀ rv = ths2.size := by
    have h1 := congrArg List.length hlist_map
    simp only [List.length_map, Array.length_toList] at h1
    exact h1
  have hprog : ∀ t : Fin (summary.numSyncThreadsRV L cid M₀ rv),
      (summary.syncModelRV L cid M₀ rv).prog t =
        (mqa2Model N K slots).prog ⟨t.1, hT_size ▸ t.2⟩ := by
    intro t
    have hget := congrArg (fun l => l[t.1]?) hlist_map
    simp only [List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem (show t.1 < ths.size from t.2),
      Array.getElem?_eq_getElem (show t.1 < ths2.size from hT_size ▸ t.2),
      Option.map_some, Option.some.injEq] at hget
    exact hget
  have hcond2 := mqa2Model_conditions N K slots
  have hneed_pos : ∀ o J, 0 < (summary.syncModelRV L cid M₀ rv).need o J := by
    intro o J
    unfold DlfSummary.syncModelRV; dsimp only
    by_cases h4 : (o % 5 == 4) = true
    · simp [h4]
    · simp only [h4, ↓reduceIte]
      cases (summary.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o with
      | some c => dsimp only; split_ifs <;> omega
      | none =>
        cases summary.objects.find? (·.objId == o) with
        | some ob =>
          dsimp only
          split_ifs <;> first | omega | exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
        | none => dsimp only; split_ifs <;> omega
  have hhasContrib_of_ex : ∀ o, (∃ e, (mqa2Model N K slots).contribObj? e = some o) →
      DlfSummary.hasContribTo ths o = true := by
    intro o ⟨e, he⟩
    obtain ⟨amt, hact⟩ := SyncModel.contribObj?_eq.mp he
    have hlt2 : e.1.1 < ths.size := by
      change e.1.1 < summary.numSyncThreadsRV L cid M₀ rv
      rw [hT_size]; exact e.1.2
    have hact1 : ((ths[e.1.1]'hlt2).map (·.1))[e.2]? = some (.contrib o amt) := by
      rw [SyncModel.actAt, SyncModel.act] at hact
      have hpe := hprog ⟨e.1.1, hlt2⟩
      dsimp only [DlfSummary.syncModelRV] at hpe
      rw [← hpe] at hact; exact hact
    rw [List.getElem?_map] at hact1
    cases hget : (ths[e.1.1]'hlt2)[e.2]? with
    | none => rw [hget] at hact1; cases hact1
    | some p =>
      rw [hget] at hact1
      have hp1 : p.1 = .contrib o amt := Option.some.inj hact1
      unfold DlfSummary.hasContribTo
      rw [Array.any_iff_exists]
      refine ⟨e.1.1, hlt2, Nat.zero_le _, hlt2, ?_⟩
      rw [List.any_eq_true]
      exact ⟨p, List.mem_of_getElem? hget, by simp [hp1]⟩
  have hneed_eq : ∀ o J,
      (∃ e, (mqa2Model N K slots).contribObj? e = some o) ∨ J < (mqa2Plan N K slots).phases o →
      (summary.syncModelRV L cid M₀ rv).need o J = (mqa2Model N K slots).need o J := by
    intro o J hused
    have hex : ∃ e, (mqa2Model N K slots).contribObj? e = some o := by
      rcases hused with h | hJ
      · exact h
      · have hsum := hcond2.1.sum o J hJ
        have hpos : 0 < (mqa2Model N K slots).need o J := mqa2Need_pos o J
        rw [← hsum] at hpos
        by_contra hno
        have hzero : ∑ e ∈ (mqa2Model N K slots).events.filter
            (fun e => (mqa2Model N K slots).contribObj? e = some o ∧ (mqa2Plan N K slots).num e = J),
            (mqa2Model N K slots).amount e = 0 := by
          apply Finset.sum_eq_zero; intro e he
          exact absurd ⟨e, (Finset.mem_filter.mp he).2.1⟩ hno
        omega
    unfold DlfSummary.syncModelRV mqa2Model; dsimp only
    by_cases h4 : o % 5 = 4
    · have h4b : (o % 5 == 4) = true := by simp [h4]
      simp only [h4b, ↓reduceIte]
      have hne1 : (o == oBar0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; intro h; subst h; unfold oBar0 barObjId at h4; omega
      simp [mqa2Need, hne1, h4b]
    · have h4b : (o % 5 == 4) = false := by simp [h4]
      simp only [h4b, ↓reduceIte]
      have hsym0 : (summary.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o = none := by
        cases hl : (summary.evalCtaThreadRV L cid M₀ rv 0).1.2.lookup o with
        | none => rfl
        | some c =>
          have hmem := mem_of_lookup_eq_some hl
          exact absurd ((hmatch 0 (by decide)).2.2 rfl (o, c) hmem) h4
      rw [hsym0]
      have hobj := summary_objects_need_eq o
      cases hfo : summary.objects.find? (·.objId == o) with
      | some ob =>
        rw [hfo] at hobj
        obtain ⟨hper, hrnd, c, hneed_c, hc_pos, hc_eq⟩ := hobj
        dsimp only; rw [hper, hrnd]
        simp only [List.isEmpty_nil, ↓reduceIte, List.lookup_nil, Option.getD_none, hneed_c]
        have hevc : DlfSummary.evalIntExt summary.carriedFolds summary.hasIntReduce
            (rvThreadEnv rv L cid 0) M₀ (.const (OfNat.ofNat c)) = some (c : ℤ) := rfl
        rw [hevc]
        simp only [Option.getD_some, Int.toNat_natCast, max_eq_right (Nat.succ_le_of_lt hc_pos)]
        exact hc_eq
      | none =>
        rw [hfo] at hobj
        obtain ⟨hneBar, hneM⟩ := hobj
        dsimp only
        have hdyn : summary.hasDynamicObjects = true := rfl
        have hcon : DlfSummary.hasContribTo ths o = true := hhasContrib_of_ex o hex
        simp only [hdyn, hcon, Bool.and_self, ↓reduceIte]
        have hneBarB : (o == oBar0) = false := by simp [hneBar]
        have hneQF : (o == oQFull 0 || o == oQFull 1 || o == oQFull 2) = false := by
          simp [(hneM 0 (by decide)).1, (hneM 1 (by decide)).1, (hneM 2 (by decide)).1]
        have hneQE : (o == oQEmpty 0 || o == oQEmpty 1 || o == oQEmpty 2) = false := by
          simp [(hneM 0 (by decide)).2.1, (hneM 1 (by decide)).2.1, (hneM 2 (by decide)).2.1]
        have hneKF : (o == oKVFull 0 || o == oKVFull 1 || o == oKVFull 2) = false := by
          simp [(hneM 0 (by decide)).2.2.1, (hneM 1 (by decide)).2.2.1, (hneM 2 (by decide)).2.2.1]
        have hneKE : (o == oKVEmpty 0 || o == oKVEmpty 1 || o == oKVEmpty 2) = false := by
          simp [(hneM 0 (by decide)).2.2.2, (hneM 1 (by decide)).2.2.2, (hneM 2 (by decide)).2.2.2]
        unfold mqa2Need
        simp only [hneBarB, h4b, hneQF, hneQE, hneKF, hneKE, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : o % 5 = 3
        · simp [h3]; exact hcon
        · by_cases h2 : o % 5 = 2 <;> simp [h3, h2]
  exact ⟨hT_size, syncModel_conditions_transport_prog hT_size hprog hneed_pos hneed_eq hcond2⟩

/-- Exact 6-condition certification for `sm90_fp8_mqa_logits` (`eaf9e9d8fe`) over the
`RunVal`-evaluated PTX synchronization model `summary.syncModelRV L cid M₀ rv`. -/
theorem mqa_dlf_conditions :
    summary.AllCtasConditionsHoldRV (memSpec (𝕜 := 𝕜)) params binding SafeMqaDlfRun := by
  intro L M₀ sz s i rv cid hSafe hL hM hSpec hpre _hcuts hcid
  obtain ⟨_, hcond⟩ := mqa_dlf_plan_match hSafe hL hM hSpec hpre hcid
  exact ⟨_, hcond⟩

/-- Master standalone, release-clean Deadlock-Freedom & Termination certificate for DeepGEMM
`sm90_fp8_mqa_logits` (`eaf9e9d8fe`) over the exact `RunVal`-evaluated PTX synchronization
model `summary.syncModelRV` (with faithful 32-lane full-warp collective barriers and exact
2-loop parameterized KV pipeline). -/
theorem mqa_dlf_cert :
    summary.AllCtasDeadlockFreeRV (memSpec (𝕜 := 𝕜)) params binding SafeMqaDlfRun :=
  DlfSummary.allCtasDeadlockFreeRV_of_conditions mqa_dlf_conditions

end Certificate

#print axioms mqa_dlf_cert

end DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.DLF
