import FA3.FlashAttnFwdCombine.Common
import Reconstruct.StructuralTactic

/-! Shared `ProofCore`-only replay combinators and `kBlockM = 8` `sLSE` / warp-max tactics
for all 27 non-varlen `FlashAttnFwdCombine` instantiations (`BM ∈ {16, 8}`, `logS ∈ {4..8}`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

namespace FA_3.FlashAttnFwdCombine.NonVarlen

open Lean Meta Elab Tactic
open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)
open FA_3.FlashAttnFwdCombine.Common

section Helpers

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

def allNVParams : List (ℕ × Width) :=
  [(0, .w32), (8, .w64), (20, .w32), (40, .w64), (48, .w64), (56, .w64), (64, .w64),
   (72, .w64), (80, .w32), (84, .w32), (88, .w32), (96, .w64), (104, .w64), (112, .w64),
   (120, .w64), (128, .w64), (136, .w64), (144, .w64), (152, .w64), (160, .w64), (168, .w64),
   (176, .w32), (180, .w32), (184, .w32), (200, .w64), (208, .w64), (216, .w64), (224, .w64),
   (232, .w64)]

theorem launch_fits_of_cuda_nv {Sizes : Type} {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {fB fH fDv : Sizes → ℕ} {fSq fNs : (sz : Sizes) → Fin (fB sz) → ℕ} {sv : StateViews}
    {E : StructuralSummary} {L : Launch 𝕜}
    (hntid : E.ntid = 256)
    (hsub : E.params.all (fun p => p ∈ allNVParams) = true)
    (hL : CudaLaunchFits (MemSpec.of (𝕜 := 𝕜) (fun sz : Sizes =>
      @FlashAttnFwdCombine_spec 𝕜 _ _ _ (fB sz) (fH sz) (fDv sz) (fSq sz) (fNs sz))
      params binding ⟨256, 1, 1⟩ [] sv) L) :
    E.LaunchFits ⟨256, 1, 1⟩ L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [hntid]; rfl) ?_ hL
  let p0 : Param := ⟨cfg.pName, 0, 248⟩
  have hp0 : p0 ∈ params := by rw [cfg.hparams]; exact List.Mem.head _
  intro p hp
  have hmem : p ∈ allNVParams := of_decide_eq_true (List.all_eq_true.mp hsub p hp)
  dsimp only [allNVParams] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨"params.b", _, 0, .int .w32 true, p0, cfg.hp_b, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_O_partial", _, 8, .pointer (.float .fp32), p0, cfg.hp_ptrOP, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_O_partial[1]", _, 20, .int .w32 true, p0, cfg.hp_sOP1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[0]", _, 40, .int .w64 true, p0, cfg.hp_stOP0, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[2]", _, 48, .int .w64 true, p0, cfg.hp_stOP2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[3]", _, 56, .int .w64 true, p0, cfg.hp_stOP3, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O_partial[4]", _, 64, .int .w64 true, p0, cfg.hp_stOP4, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_LSE_partial", _, 72, .pointer (.float .fp32), p0, cfg.hp_ptrLP, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[0]", _, 80, .int .w32 true, p0, cfg.hp_sLP0, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[1]", _, 84, .int .w32 true, p0, cfg.hp_sLP1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.shape_LSE_partial[2]", _, 88, .int .w32 true, p0, cfg.hp_sLP2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[1]", _, 96, .int .w64 true, p0, cfg.hp_stLP1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[2]", _, 104, .int .w64 true, p0, cfg.hp_stLP2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE_partial[3]", _, 112, .int .w64 true, p0, cfg.hp_stLP3, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_O", _, 120, .pointer (.float cfg.oFmt), p0, cfg.hp_ptrO, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[0]", _, 128, .int .w64 true, p0, cfg.hp_stO0, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[2]", _, 136, .int .w64 true, p0, cfg.hp_stO2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_O[3]", _, 144, .int .w64 true, p0, cfg.hp_stO3, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.ptr_LSE", _, 152, .pointer (.float .fp32), p0, cfg.hp_ptrLSE, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE[1]", _, 160, .int .w64 true, p0, cfg.hp_stLSE1, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.stride_LSE[2]", _, 168, .int .w64 true, p0, cfg.hp_stLSE2, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_divmod.divisor", _, 176, .int .w32 true, p0, cfg.hp_fdDiv, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_divmod.multiplier", _, 180, .int .w32 false, p0, cfg.hp_fdMul, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqlen_divmod.shift_right", _, 184, .int .w32 false, p0, cfg.hp_fdShr, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.cu_seqlens", _, 200, .pointer (.int .w32 true), p0, cfg.hp_cu, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.seqused", _, 208, .pointer (.int .w32 true), p0, cfg.hp_seqused, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.num_splits_dynamic_ptr", _, 216, .pointer (.int .w32 true), p0, cfg.hp_nsPtr, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.varlen_batch_idx_ptr", _, 224, .pointer (.int .w32 true), p0, cfg.hp_vbPtr, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"params.semaphore_to_reset", _, 232, .pointer (.int .w32 true), p0, cfg.hp_sem, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

def mviRow16InvOff (off r : Nat) : Nat :=
  let v := (r * 4 + off) ^^^ off
  (((((v >>> 2) &&& 1) <<< 4) ^^^ (((v >>> 3) &&& 1) <<< 5)) ^^^
    (((v >>> 4) &&& 1) <<< 6)) ^^^ (((v >>> 5) &&& 1) <<< 7)

theorem mviRow16InvOff_eq (off : Nat) (hoff : off % 64 = 0) :
    ∀ r : Nat, r < 16 → mviRow16InvOff off r = r * 16 := by
  intro r hr
  have hv : ((r * 4 + off) ^^^ off) = r * 4 := by
    obtain ⟨k, hk⟩ : ∃ k, off = 64 * k := ⟨off / 64, by omega⟩
    rw [hk, Nat.add_comm]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    by_cases hi : i < 6
    · have h1 : (64 * k).testBit i = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h64 : 64 * k = 2 ^ i * (2 * (2 ^ (5 - i) * k)) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 ^ i * 2 = 2 ^ (i + 1) by rw [Nat.pow_succ]]
          rw [← Nat.pow_add, show i + 1 + (5 - i) = 6 by omega]
        rw [h64, Nat.mul_div_cancel_left _ (by positivity)]; simp
      have h2 : (64 * k + r * 4).testBit i = (r * 4).testBit i := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have h64 : 64 * k = 2 ^ i * (2 * (2 ^ (5 - i) * k)) := by
          rw [← Nat.mul_assoc, ← Nat.mul_assoc, show 2 ^ i * 2 = 2 ^ (i + 1) by rw [Nat.pow_succ]]
          rw [← Nat.pow_add, show i + 1 + (5 - i) = 6 by omega]
        rw [h64, Nat.mul_add_div (by positivity)]; simp [Nat.add_mod]
      rw [h1, h2, Bool.xor_false]
    · have h2 : (64 * k + r * 4).testBit i = (64 * k).testBit i := by
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 64 * 2 ^ (i - 6) := by
          rw [show (64 : ℕ) = 2 ^ 6 by decide, ← Nat.pow_add, show 6 + (i - 6) = i by omega]
        have hq1 : (64 * k + r * 4) / 64 = k := by omega
        have hq2 : (64 * k) / 64 = k := by omega
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hq1, hq2]
      have h1 : (r * 4).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : r * 4 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2, Bool.xor_self]
  dsimp only [mviRow16InvOff]; rw [hv]
  have : ∀ n : Fin 16,
      ((((((n.val * 4) >>> 2) &&& 1) <<< 4) ^^^ ((((n.val * 4) >>> 3) &&& 1) <<< 5)) ^^^
        ((((n.val * 4) >>> 4) &&& 1) <<< 6)) ^^^ ((((n.val * 4) >>> 5) &&& 1) <<< 7) = n.val * 16 := by decide
  exact this ⟨r, hr⟩

theorem o_addr_aligned_f16 {p sO3 sO0 sO2 b i h col k : ℤ}
    (hp : p % 16 = 0) (hs0 : 4 ∣ sO0) (hs2 : 4 ∣ sO2) (hs3 : 4 ∣ sO3) (hcol : 2 ∣ col) :
    (p + (b * sO3 + i * sO0 + h * sO2 + (col + k)) * 2 - k * 2) % 4 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨q0, rfl⟩ := hs0; obtain ⟨q2, rfl⟩ := hs2; obtain ⟨q3, rfl⟩ := hs3; obtain ⟨qc, rfl⟩ := hcol
  have heq : 16 * qp + (b * (4 * q3) + i * (4 * q0) + h * (4 * q2) + (2 * qc + k)) * 2 - k * 2 =
      4 * (4 * qp + 2 * (b * q3 + i * q0 + h * q2) + qc) := by ring
  rw [heq, Int.mul_emod_right]

theorem oaccum_addr_aligned_nv {p s2 s4 s0 s3 s b i h col j : ℤ}
    (hp : p % 16 = 0) (hs0 : 4 ∣ s0) (hs2 : 4 ∣ s2) (hs3 : 4 ∣ s3) (hs4 : 4 ∣ s4) (hcol : 4 ∣ col) :
    (p + (s * s2 + b * s4 + i * s0 + h * s3 + (col + j)) * 4 - j * 4) % 16 = 0 := by
  obtain ⟨qp, rfl⟩ : 16 ∣ p := Int.dvd_of_emod_eq_zero hp
  obtain ⟨q0, rfl⟩ := hs0; obtain ⟨q2, rfl⟩ := hs2; obtain ⟨q3, rfl⟩ := hs3
  obtain ⟨q4, rfl⟩ := hs4; obtain ⟨qc, rfl⟩ := hcol
  have heq : 16 * qp + (s * (4 * q2) + b * (4 * q4) + i * (4 * q0) + h * (4 * q3) + (4 * qc + j)) * 4 - j * 4 =
      16 * (qp + s * q2 + b * q4 + i * q0 + h * q3 + qc) := by ring
  rw [heq, Int.mul_emod_right]

theorem writerAtRV_zxy {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {w : WriteEventSummary}
    {idx : List ℤ} {tx ty tz : SymTerm} {cx cy cz tw : ℕ}
    (hloop : w.loop = none)
    (hcx : w.writerCta.lookup (.sreg .ctaidX) = some tx)
    (hcy : w.writerCta.lookup (.sreg .ctaidY) = some ty)
    (hcz : w.writerCta.lookup (.sreg .ctaidZ) = some tz)
    (hx : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tx = some cx)
    (hy : evalIntRV rv (atIndices (launchEnv L) idx) M₀ ty = some cy)
    (hz : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tz = some cz)
    (ht : evalIntRV rv (atIndices (launchEnv L) idx) M₀ w.writerThread = some tw) :
    w.writerAtRV L M₀ rv idx = some (⟨cx, cy, cz⟩, tw, 0) := by
  simp [WriteEventSummary.writerAtRV, hloop, hcx, hcy, hcz, hx, hy, hz, ht]

theorem writerAtRV_zx {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {w : WriteEventSummary}
    {idx : List ℤ} {tx tz : SymTerm} {cx cz tw : ℕ}
    (hloop : w.loop = none)
    (hcx : w.writerCta.lookup (.sreg .ctaidX) = some tx)
    (hcy : w.writerCta.lookup (.sreg .ctaidY) = none)
    (hcz : w.writerCta.lookup (.sreg .ctaidZ) = some tz)
    (hx : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tx = some cx)
    (hz : evalIntRV rv (atIndices (launchEnv L) idx) M₀ tz = some cz)
    (ht : evalIntRV rv (atIndices (launchEnv L) idx) M₀ w.writerThread = some tw) :
    w.writerAtRV L M₀ rv idx = some (⟨cx, 0, cz⟩, tw, 0) := by
  simp [WriteEventSummary.writerAtRV, hloop, hcx, hcy, hcz, hx, hz, ht]

theorem finish_o_write_f16_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    (hoW : cfg.oFmt.regWidth? = some .w16)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {w : WriteEventSummary}
    (hview : w.elem.view = 0) (hbytes : w.bytes = 4) (hspan : w.span = 2)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H)
    {d0 lane : ℤ} (hlane2 : 2 ∣ d0 + lane) (hd0 : 0 ≤ d0 + lane) (hd1 : d0 + lane + 1 < (Dv : ℤ))
    (haddr : evalIntRV rv env M₀ w.addr =
      some ((paramInt L 120 .w64 +
        (bMemOf L M₀ b * signedBits .w64 (paramInt L 144 .w64) +
         (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) + (d0 + lane)) * 2) % 2 ^ 64))
    (hidx : w.elem.indicesAtRV rv env M₀ = some [(b : ℤ), (i_f : ℤ), (h_f : ℤ), d0 + lane]) :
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
  obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_o_view_nv cfg (oW := .w16) hoW F hlay
  refine ⟨view, by rw [hview]; exact hv0, f_layout, hfl, _, hidx, _, haddr,
    by omega, by rw [hbytes]; decide, Or.inl ?_⟩
  intro k hk
  rw [hspan] at hk
  let d_f : Fin Dv := ⟨(d0 + lane + k).toNat, by omega⟩
  have hdf : (d_f : ℤ) = d0 + lane + k := by dsimp only [d_f]; omega
  have hbump : bumpLast [(b : ℤ), (i_f : ℤ), (h_f : ℤ), d0 + lane] k =
      [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] := by
    simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, hdf]
  refine ⟨hbump ▸ hinSh b i_f h_f d_f _ rfl, fun e he => ?_⟩
  rw [hbump] at he
  refine ⟨_, .float cfg.oFmt, .w16, heval_e e b i_f h_f d_f he, hoW, by rw [hspan, hbytes]; decide, ?_, ?_⟩
  · simp only [Width.bytes, hdf]; congr 1; ring
  · refine Or.inr ?_
    rw [hbytes]; simp only [Width.bytes, hdf]
    exact o_addr_aligned_f16 F.hp120_al F.hsO0_al F.hsO2_al F.hsO3_al hlane2

theorem finish_o_write_fp32_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    (hoW : cfg.oFmt.regWidth? = some .w32)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {w : WriteEventSummary}
    (hview : w.elem.view = 0) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv)
    (haddr : evalIntRV rv env M₀ w.addr =
      some ((paramInt L 120 .w64 +
        (bMemOf L M₀ b * signedBits .w64 (paramInt L 144 .w64) +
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
  obtain ⟨view, hv0, f_layout, hfl, hinSh, heval_e⟩ := eval_o_view_nv cfg (oW := .w32) hoW F hlay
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

theorem finish_lse_write_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q)
      (FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ B H Dv seqlen_q numSplits).Layout = some layout)
    {w : WriteEventSummary}
    (hview : w.elem.view = 1) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (b : Fin B) (h_f : Fin H) (i_f : Fin (seqlen_q b))
    (haddr : evalIntRV rv env M₀ w.addr =
      some ((paramInt L 152 .w64 +
        (bMemOf L M₀ b * signedBits .w64 (paramInt L 168 .w64) + (i_f : ℤ) +
         (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64)) * 4) % 2 ^ 64))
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
  obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lse_view_nv cfg F hlay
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

theorem finish_lseaccum_read_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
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
         (i_f : ℤ) + bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64))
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
  obtain ⟨view, hv1, f_layout, hfl, hinSh, heval_e⟩ := eval_lseaccum_view_nv cfg F hlay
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

theorem finish_oaccum_read_nv {params : List Param} {binding : Binding}
    (cfg : NonVarlenCfg params binding)
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    {s_st : FlashAttnFwdCombine_State 𝕜 B H Dv seqlen_q}
    {i_in : FlashAttnFwdCombine_In 𝕜 B H Dv seqlen_q numSplits}
    {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)}
    (F : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ B H Dv seqlen_q numSplits)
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
         bMemOf L M₀ b * signedBits .w64 (paramInt L 64 .w64) +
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
    eval_oaccum_view_nv cfg (s_st := s_st) (i_in := i_in) F hlay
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
    exact oaccum_addr_aligned_nv F.hp8_al F.hsOP0_al F.hsOP2_al F.hsOP3_al F.hsOP4_al hcol4

theorem cutLine_trivial_rv {E : StructuralSummary} {L : Launch 𝕜} {M₀ : Mem 𝕜} {rv : RunVal 𝕜}
    {cl : CutLineSummary} (hvc : isValueCutCall cl.call = false) (hrh : cl.rawHolds = []) :
    E.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t _ _ iter _
  refine ⟨fun h => by rw [hvc] at h; exact Bool.noConfusion h, fun _ hm => by rw [hrh] at hm; exact nomatch hm⟩

theorem evalIntRV_mod64_of_signed {a b c d : ℤ}
    (h : (a - b) % 2 ^ 64 = 0) : a % 2 ^ 64 = b % 2 ^ 64 :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h

theorem signedBits_w64_congr_add {x y z : ℤ} :
    (x + y * signedBits .w64 z) % 2 ^ 64 = (x + y * z) % 2 ^ 64 := by
  set s := signedBits .w64 z
  obtain ⟨k, hk⟩ := signedBits_w64_exists z
  change z = s + k * 2 ^ 64 at hk
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨-y * k, ?_⟩)
  rw [hk]; ring

theorem evalIntRV_xor32_any {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .xor ⟨bas, .w32⟩) a b) =
      some ((((x % 2 ^ 32).toNat ^^^ (y % 2 ^ 32).toNat) : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .xor) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hs : ∀ z : ℤ, (if bas = Basic.s then toSigned Width.w32 z else z) % 2 ^ 32 = z % 2 ^ 32 := by
    intro z; split_ifs
    · unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    · rfl
  rw [hs x, hs y]
  have hlt : (x % 2 ^ 32).toNat ^^^ (y % 2 ^ 32).toNat < 2 ^ 32 :=
    Nat.xor_lt_two_pow (by have := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2 ^ 32); omega)
      (by have := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 2 ^ 32); omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

theorem evalIntRV_or32_any {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℤ}
    (ha : evalIntRV rv env M a = some x) (hb : evalIntRV rv env M b = some y) :
    evalIntRV rv env M (.app2 (.ibin .or ⟨bas, .w32⟩) a b) =
      some ((((x % 2 ^ 32).toNat ||| (y % 2 ^ 32).toNat) : ℕ) : ℤ) := by
  rw [evalIntRV_ibin (op := .or) (t := ⟨bas, .w32⟩) ha hb rfl, Option.some.injEq]
  simp only [ITy.read, bitsOf, Width.bits]
  have hs : ∀ z : ℤ, (if bas = Basic.s then toSigned Width.w32 z else z) % 2 ^ 32 = z % 2 ^ 32 := by
    intro z; split_ifs
    · unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
    · rfl
  rw [hs x, hs y]
  have hlt : (x % 2 ^ 32).toNat ||| (y % 2 ^ 32).toNat < 2 ^ 32 :=
    Nat.or_lt_two_pow (by have := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2 ^ 32); omega)
      (by have := Int.emod_lt_of_pos y (by norm_num : (0 : ℤ) < 2 ^ 32); omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

theorem definedU32RV_shr {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    ∃ v : ℤ, evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) a b) = some v ∧ 0 ≤ v ∧ v < 2 ^ 32 := by
  obtain ⟨va, hva⟩ := ha; obtain ⟨vb, hvb⟩ := hb
  exact ⟨_, evalIntRV_shr hva hvb, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩

theorem definedU32RV_xor {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} (ha : DefinedRV rv env M a) (hb : DefinedRV rv env M b) :
    ∃ v : ℤ, evalIntRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩) a b) = some v ∧ 0 ≤ v ∧ v < 2 ^ 32 := by
  obtain ⟨va, hva⟩ := ha; obtain ⟨vb, hvb⟩ := hb
  have h := evalIntRV_xor32_any (bas := .u) hva hvb
  have hlt : (va % 2 ^ 32).toNat ^^^ (vb % 2 ^ 32).toNat < 2 ^ 32 :=
    Nat.xor_lt_two_pow (by have := Int.emod_lt_of_pos va (by norm_num : (0 : ℤ) < 2 ^ 32); omega)
      (by have := Int.emod_lt_of_pos vb (by norm_num : (0 : ℤ) < 2 ^ 32); omega)
  exact ⟨_, h, Int.natCast_nonneg _, by exact_mod_cast hlt⟩

theorem evalIntRV_setp_eq_w32 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a b : SymTerm} {x y : ℕ}
    (ha : evalIntRV rv env M a = some (x : ℤ)) (hb : evalIntRV rv env M b = some (y : ℤ))
    (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    evalIntRV rv env M (.app2 (.setp .eq ⟨bas, .w32⟩) a b) =
      some (if x = y then 1 else 0) := by
  rw [evalIntRV_setp (c := .eq) (t := ⟨bas, .w32⟩) ha hb]
  cases bas <;> simp only [ITy.read, Width.bits, Cmp.eval, ↓reduceIte,
    toSigned_w32_of_lt (by omega : (x : ℤ) < 2 ^ 31),
    toSigned_w32_of_lt (by omega : (y : ℤ) < 2 ^ 31),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (x : ℤ) < 2 ^ 32),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega : (y : ℤ) < 2 ^ 32)]
  all_goals (by_cases h : x = y <;> simp [h])

def swiz8InvTerm (x : SymTerm) : SymTerm :=
  let u32 : ITy := ⟨.u, .w32⟩
  let b5 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 5)) (.const 1)
  let b0 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 0)) (.const 1)) b5
  let b6 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 6)) (.const 1)
  let b1 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 1)) (.const 1)) b6
  let b7 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 7)) (.const 1)
  let b2 := SymTerm.app2 (.ibin .xor u32) (.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 2)) (.const 1)) b7
  let b3 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 3)) (.const 1)
  let b4 := SymTerm.app2 (.ibin .and u32) (.app2 (.shr u32) x (.const 4)) (.const 1)
  let p01 := SymTerm.app2 (.ibin .xor u32) (.app2 (.shl u32) b0 (.const 0)) (.app2 (.shl u32) b1 (.const 1))
  let p02 := SymTerm.app2 (.ibin .xor u32) p01 (.app2 (.shl u32) b2 (.const 2))
  let p03 := SymTerm.app2 (.ibin .xor u32) p02 (.app2 (.shl u32) b3 (.const 3))
  let p04 := SymTerm.app2 (.ibin .xor u32) p03 (.app2 (.shl u32) b4 (.const 4))
  let p05 := SymTerm.app2 (.ibin .xor u32) p04 (.app2 (.shl u32) b5 (.const 5))
  let p06 := SymTerm.app2 (.ibin .xor u32) p05 (.app2 (.shl u32) b6 (.const 6))
  SymTerm.app2 (.ibin .xor u32) p06 (.app2 (.shl u32) b7 (.const 7))

def swiz8ChunkAddr (t c : Nat) : Nat :=
  let a0 := swiz8 t * 4
  let d1 := if (c &&& 1) = 1 then (if ((t % 32) &&& 1) = 1 then 992 else 1056) else 0
  let d2 := if (c &&& 2) = 2 then (if ((t % 32) &&& 2) = 0 then 2112 else 1984) else 0
  let d4 := if (c &&& 4) = 4 then 4096 else 0
  a0 + d1 + d2 + d4

def swiz8ChunkXor (c : Nat) : Nat :=
  (if (c &&& 1) = 1 then 264 else 0) + (if (c &&& 2) = 2 then 528 else 0)

def swiz8OfTc (tc : Nat) : Nat :=
  (((tc / 8) * 8) ||| (tc % 8)) ^^^ (((tc / 8) >>> 2) &&& 7)

theorem swiz8OfTc_lt_256 (tc : Nat) (h : tc < 256) : swiz8OfTc tc < 256 :=
  (by decide : ∀ n : Fin 256, swiz8OfTc n.val < 256) ⟨tc, h⟩

def swiz8D1 (tc : Nat) : Nat :=
  if ((tc / 8) &&& 1) = 1 then 248 else 264

def swiz8D2 (tc : Nat) : Nat :=
  if ((tc / 8) &&& 2) = 0 then 528 else 496

def swiz8WriteAddr (tc c : Nat) : Nat :=
  let s := swiz8OfTc tc
  let d1 := if (c &&& 1) = 1 then swiz8D1 tc else 0
  let d2 := if (c &&& 2) = 2 then swiz8D2 tc else 0
  let d4 := if (c &&& 4) = 4 then 4096 else 0
  (s + d1 + d2) * 4 + d4

theorem swiz8ChunkAddr_range : ∀ t : Nat, t < 256 → ∀ c : Nat, c < 8 →
    c * 1024 ≤ swiz8ChunkAddr t c ∧ swiz8ChunkAddr t c < (c + 1) * 1024 := by
  intro t ht c hc
  have : ∀ (n : Fin 256) (k : Fin 8),
      k.val * 1024 ≤ swiz8ChunkAddr n.val k.val ∧ swiz8ChunkAddr n.val k.val < (k.val + 1) * 1024 := by decide
  exact this ⟨t, ht⟩ ⟨c, hc⟩

theorem swiz8WriteAddr_range : ∀ tc : Nat, tc < 256 → ∀ c : Nat, c < 8 →
    c * 1024 ≤ swiz8WriteAddr tc c ∧ swiz8WriteAddr tc c < (c + 1) * 1024 := by
  intro tc htc c hc
  have : ∀ (n : Fin 256) (k : Fin 8),
      k.val * 1024 ≤ swiz8WriteAddr n.val k.val ∧ swiz8WriteAddr n.val k.val < (k.val + 1) * 1024 := by decide
  exact this ⟨tc, htc⟩ ⟨c, hc⟩

theorem swiz8WriteAddr_eq_chunk : ∀ t : Nat, t < 256 → ∀ c : Nat, c < 8 →
    swiz8WriteAddr ((t % 32) * 8 + t / 32) c = swiz8ChunkAddr t c := by
  intro t ht c hc
  have : ∀ (n : Fin 256) (k : Fin 8),
      swiz8WriteAddr ((n.val % 32) * 8 + n.val / 32) k.val = swiz8ChunkAddr n.val k.val := by decide
  exact this ⟨t, ht⟩ ⟨c, hc⟩

theorem swiz8Inv_mod256 (n : Nat) : swiz8Inv n = swiz8Inv (n % 256) := by
  dsimp only [swiz8Inv]
  have hb : ∀ k : Nat, k < 8 → ((n >>> k) &&& 1) = (((n % 256) >>> k) &&& 1) := by
    intro k hk
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    set q := n / 256
    set r := n % 256
    have hpow : 256 = 2 ^ k * (2 * 2 ^ (7 - k)) := by
      rw [← Nat.mul_assoc, show 2 ^ k * 2 = 2 ^ (k + 1) by rw [Nat.pow_succ], ← Nat.pow_add,
        show k + 1 + (7 - k) = 8 by omega]
    have hdiv : n = q * 256 + r := (Nat.div_add_mod' n 256).symm
    have h1 : (q * (2 ^ k * (2 * 2 ^ (7 - k))) + r) / 2 ^ k = q * (2 * 2 ^ (7 - k)) + r / 2 ^ k := by
      rw [show q * (2 ^ k * (2 * 2 ^ (7 - k))) = 2 ^ k * (q * (2 * 2 ^ (7 - k))) by ring]
      exact Nat.mul_add_div (by positivity) _ _
    rw [hdiv, hpow, h1, show q * (2 * 2 ^ (7 - k)) = 2 * (q * 2 ^ (7 - k)) by ring, Nat.mul_add_mod]
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

theorem swiz8Inv_lt_256 (n : Nat) : swiz8Inv n < 256 := by
  rw [swiz8Inv_mod256]
  have : ∀ k : Fin 256, swiz8Inv k.val < 256 := by decide
  exact this ⟨n % 256, Nat.mod_lt _ (by omega)⟩

theorem swiz8Inv_chunk_direct : ∀ t : Nat, t < 256 → ∀ c : Nat, c < 8 →
    swiz8Inv ((swiz8ChunkAddr t c >>> 2) ^^^ swiz8ChunkXor c) = (t % 32) * 8 + t / 32 := by
  intro t ht c hc
  have : ∀ (n : Fin 256) (k : Fin 8),
      swiz8Inv ((swiz8ChunkAddr n.val k.val >>> 2) ^^^ swiz8ChunkXor k.val) = (n.val % 32) * 8 + n.val / 32 := by decide
  exact this ⟨t, ht⟩ ⟨c, hc⟩

theorem swiz8Inv_chunk_sub4096 : ∀ t : Nat, t < 256 → ∀ c : Nat, 4 ≤ c → c < 8 →
    swiz8Inv (((swiz8ChunkAddr t c - 4096) >>> 2) ^^^ swiz8ChunkXor c) = (t % 32) * 8 + t / 32 := by
  intro t ht c hc4 hc
  have : ∀ (n : Fin 256) (k : Fin 8), 4 ≤ k.val →
      swiz8Inv (((swiz8ChunkAddr n.val k.val - 4096) >>> 2) ^^^ swiz8ChunkXor k.val) = (n.val % 32) * 8 + n.val / 32 := by decide
  exact this ⟨t, ht⟩ ⟨c, hc⟩ hc4

theorem evalIntRV_swiz8Inv_any {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {v : ℤ}
    (hx : evalIntRV rv env M x = some v) (hv0 : 0 ≤ v) (hv32 : v < 2 ^ 32) :
    evalIntRV rv env M (swiz8InvTerm x) = some (swiz8Inv v.toNat : ℤ) := by
  set n : ℕ := v.toNat
  have hv_eq : v = (n : ℤ) := by omega
  have hn_lt : n < 2 ^ 32 := by omega
  have hbit : ∀ k : ℕ, k ≤ 7 →
      evalIntRV rv env M (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) x (.const (k : ℤ))) (.const 1)) =
        some (((n >>> k) &&& 1 : ℕ) : ℤ) := by
    intro k hk
    have hsh : evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) x (.const (k : ℤ))) = some ((n >>> k : ℕ) : ℤ) := by
      rw [evalIntRV_shr hx (evalIntRV_const _ _ _ _)]
      simp only [ITy.read, Width.bits, Int.toNat_natCast, Nat.min_eq_left (by omega : k ≤ 32), reduceCtorEq, ↓reduceIte]
      rw [hv_eq, Nat.shiftRight_eq_div_pow]
      have hdiv_lt : n / 2 ^ k < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn_lt
      rw [Option.some.injEq, show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by simp, ← Int.natCast_ediv,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hdiv_lt)]
    have ha := evalIntRV_and32_any (bas := .u) hsh (evalIntRV_const _ _ _ 1)
    have hlt1 : n >>> k < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn_lt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt1), Int.toNat_natCast] at ha
    simpa using ha
  have hb0 := hbit 0 (by omega); have hb1 := hbit 1 (by omega); have hb2 := hbit 2 (by omega)
  have hb3 := hbit 3 (by omega); have hb4 := hbit 4 (by omega); have hb5 := hbit 5 (by omega)
  have hb6 := hbit 6 (by omega); have hb7 := hbit 7 (by omega)
  have hxr : ∀ (a b : SymTerm) (pa pb : ℕ), pa < 256 → pb < 256 →
      evalIntRV rv env M a = some (pa : ℤ) → evalIntRV rv env M b = some (pb : ℤ) →
      evalIntRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩) a b) = some (((pa ^^^ pb : ℕ) : ℤ)) := by
    intro a b pa pb hpa hpb ha hb
    have h := evalIntRV_xor32_any (bas := .u) ha hb
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast] at h
    exact h
  have hshl : ∀ (a : SymTerm) (pa k : ℕ), pa < 2 → k ≤ 7 →
      evalIntRV rv env M a = some (pa : ℤ) →
      evalIntRV rv env M (.app2 (.shl ⟨.u, .w32⟩) a (.const (k : ℤ))) = some (((pa <<< k : ℕ) : ℤ)) := by
    intro a pa k hpa hk ha
    have h := evalIntRV_shl32_exact (bas := .u) (k := k) ha (evalIntRV_const _ _ _ _) (by omega)
      (mul_nonneg (Int.natCast_nonneg _) (by positivity))
      (by have : (2 : ℤ) ^ k ≤ 128 := by exact_mod_cast Nat.pow_le_pow_right (by omega) hk
          nlinarith)
    rw [h, Option.some.injEq, Nat.shiftLeft_eq]; push_cast; rfl
  have hbit_lt2 : ∀ k, ((n >>> k) &&& 1) < 2 := fun k => by rw [Nat.and_one_is_mod]; omega
  have hx0 := hxr _ _ _ _ (by have := hbit_lt2 0; omega) (by have := hbit_lt2 5; omega) hb0 hb5
  have hx1 := hxr _ _ _ _ (by have := hbit_lt2 1; omega) (by have := hbit_lt2 6; omega) hb1 hb6
  have hx2 := hxr _ _ _ _ (by have := hbit_lt2 2; omega) (by have := hbit_lt2 7; omega) hb2 hb7
  have hx_lt2 : ∀ a b : ℕ, a < 2 → b < 2 → a ^^^ b < 2 := by
    intro a b ha hb; interval_cases a <;> interval_cases b <;> decide
  have hs0 := hshl _ _ 0 (hx_lt2 _ _ (hbit_lt2 0) (hbit_lt2 5)) (by omega) hx0
  have hs1 := hshl _ _ 1 (hx_lt2 _ _ (hbit_lt2 1) (hbit_lt2 6)) (by omega) hx1
  have hs2 := hshl _ _ 2 (hx_lt2 _ _ (hbit_lt2 2) (hbit_lt2 7)) (by omega) hx2
  have hs3 := hshl _ _ 3 (hbit_lt2 3) (by omega) hb3
  have hs4 := hshl _ _ 4 (hbit_lt2 4) (by omega) hb4
  have hs5 := hshl _ _ 5 (hbit_lt2 5) (by omega) hb5
  have hs6 := hshl _ _ 6 (hbit_lt2 6) (by omega) hb6
  have hs7 := hshl _ _ 7 (hbit_lt2 7) (by omega) hb7
  have hxor_lt : ∀ a b : ℕ, a < 256 → b < 256 → a ^^^ b < 256 := fun a b ha hb =>
    Nat.xor_lt_two_pow (n := 8) (by omega) (by omega)
  have hshl_lt : ∀ a k : ℕ, a < 2 → k ≤ 7 → a <<< k < 256 := fun a k ha hk => by
    rw [Nat.shiftLeft_eq]
    have : 2 ^ k ≤ 128 := Nat.pow_le_pow_right (by omega) hk
    nlinarith
  have hp1 := hxr _ _ _ _ (hshl_lt _ 0 (hx_lt2 _ _ (hbit_lt2 0) (hbit_lt2 5)) (by omega)) (hshl_lt _ 1 (hx_lt2 _ _ (hbit_lt2 1) (hbit_lt2 6)) (by omega)) hs0 hs1
  have hp2 := hxr _ _ _ _ (hxor_lt _ _ (hshl_lt _ 0 (hx_lt2 _ _ (hbit_lt2 0) (hbit_lt2 5)) (by omega)) (hshl_lt _ 1 (hx_lt2 _ _ (hbit_lt2 1) (hbit_lt2 6)) (by omega))) (hshl_lt _ 2 (hx_lt2 _ _ (hbit_lt2 2) (hbit_lt2 7)) (by omega)) hp1 hs2
  have hp2_lt : (((((n >>> 0) &&& 1) ^^^ ((n >>> 5) &&& 1)) <<< 0) ^^^ ((((n >>> 1) &&& 1) ^^^ ((n >>> 6) &&& 1)) <<< 1)) ^^^ ((((n >>> 2) &&& 1) ^^^ ((n >>> 7) &&& 1)) <<< 2) < 256 :=
    hxor_lt _ _ (hxor_lt _ _ (hshl_lt _ 0 (hx_lt2 _ _ (hbit_lt2 0) (hbit_lt2 5)) (by omega)) (hshl_lt _ 1 (hx_lt2 _ _ (hbit_lt2 1) (hbit_lt2 6)) (by omega))) (hshl_lt _ 2 (hx_lt2 _ _ (hbit_lt2 2) (hbit_lt2 7)) (by omega))
  have hp3 := hxr _ _ _ _ hp2_lt (hshl_lt _ 3 (hbit_lt2 3) (by omega)) hp2 hs3
  have hp3_lt := hxor_lt _ _ hp2_lt (hshl_lt _ 3 (hbit_lt2 3) (by omega))
  have hp4 := hxr _ _ _ _ hp3_lt (hshl_lt _ 4 (hbit_lt2 4) (by omega)) hp3 hs4
  have hp4_lt := hxor_lt _ _ hp3_lt (hshl_lt _ 4 (hbit_lt2 4) (by omega))
  have hp5 := hxr _ _ _ _ hp4_lt (hshl_lt _ 5 (hbit_lt2 5) (by omega)) hp4 hs5
  have hp5_lt := hxor_lt _ _ hp4_lt (hshl_lt _ 5 (hbit_lt2 5) (by omega))
  have hp6 := hxr _ _ _ _ hp5_lt (hshl_lt _ 6 (hbit_lt2 6) (by omega)) hp5 hs6
  have hp6_lt := hxor_lt _ _ hp5_lt (hshl_lt _ 6 (hbit_lt2 6) (by omega))
  have hp7 := hxr _ _ _ _ hp6_lt (hshl_lt _ 7 (hbit_lt2 7) (by omega)) hp6 hs7
  exact hp7

theorem evalIntRV_swiz8_adj_lt256 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc : SymTerm} {v : ℕ}
    (htc : evalIntRV rv env M tc = some (v : ℤ)) (hv : v < 256) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) tc
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tc (.const 31)) (.const 29))) = some (v : ℤ) := by
  have hs1 := evalIntRV_shr_s32_of_lt (k := 31) htc (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
  have hq1 : (v : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hq1] at hs1
  have hs2 := evalIntRV_shr_u32 (k := 29) hs1 (evalIntRV_const _ _ _ 29) (by decide) (by omega) (by omega)
  have hq2 : (0 : ℤ) / 2 ^ 29 = 0 := rfl
  rw [hq2] at hs2
  simpa using evalIntRV_add32_exact (bas := .s) htc hs2 (by omega) (by omega)

theorem evalIntRV_swiz8_split_local0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj : SymTerm} {tc : ℕ}
    (hadj : evalIntRV rv env M tadj = some (tc : ℤ)) (htc : tc < 256) :
    evalIntRV rv env M (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 3)) = some ((tc / 8 : ℕ) : ℤ) := by
  have hs := evalIntRV_shr_s32_of_lt (k := 3) hadj (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
  rw [hs, Option.some.injEq]; omega

theorem evalIntRV_swiz8_split_local_off {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tadj : SymTerm} {tc off : ℕ}
    (hadj : evalIntRV rv env M tadj = some (tc : ℤ)) (htc : tc < 256) (hoff : off < 2 ^ 30) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) tadj (.const 3)) (.const (off : ℤ))) =
      some (((tc / 8 + off : ℕ) : ℤ)) := by
  have hs := evalIntRV_swiz8_split_local0 hadj htc
  have ha := evalIntRV_add32_exact (bas := .s) hs (evalIntRV_const _ _ _ (off : ℤ)) (by omega) (by omega)
  rw [ha, Option.some.injEq]; push_cast; ring

theorem evalIntRV_swiz8_row_local {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc tadj : SymTerm} {v : ℕ}
    (htc : evalIntRV rv env M tc = some (v : ℤ))
    (hadj : evalIntRV rv env M tadj = some (v : ℤ)) (hv : v < 256) :
    evalIntRV rv env M (.app2 (.ibin .sub ⟨.s, .w32⟩) tc (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 4294967288))) =
      some ((v % 8 : ℕ) : ℤ) := by
  have ha := evalIntRV_and32 (bas := .b) hadj (evalIntRV_const _ _ _ 4294967288) (by omega) (by omega) (by norm_num) (by norm_num)
  have hmask : ((v : ℤ).toNat &&& (4294967288 : ℤ).toNat) = (v / 8) * 8 := by
    have : ∀ n : Fin 256, (n.val &&& 4294967288) = (n.val / 8) * 8 := by decide
    simpa using this ⟨v, hv⟩
  rw [hmask] at ha
  have hsub := evalIntRV_sub32_exact (bas := .s) htc ha (by omega) (by omega)
  rw [hsub, Option.some.injEq]; omega

theorem evalIntRV_swiz8_core_adj {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc tadj tsplit : SymTerm} {v : ℕ}
    (htc : evalIntRV rv env M tc = some (v : ℤ))
    (hadj : evalIntRV rv env M tadj = some (v : ℤ))
    (hsp : evalIntRV rv env M tsplit = some ((v / 8 : ℕ) : ℤ)) (hv : v < 256) :
    evalIntRV rv env M
      (.app2 (.ibin .xor ⟨.b, .w32⟩)
        (.app2 (.ibin .or ⟨.b, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) tadj (.const 248))
          (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 7)))
        (.app2 (.ibin .and ⟨.b, .w32⟩)
          (.app2 (.shr ⟨.u, .w32⟩) tsplit (.const 2))
          (.const 7))) = some (swiz8OfTc v : ℤ) := by
  have ha1 := evalIntRV_and32_any (bas := .b) hadj (evalIntRV_const _ _ _ 248)
  have ha2 := evalIntRV_and32_any (bas := .b) htc (evalIntRV_const _ _ _ 7)
  have hsh := evalIntRV_shr_u32 (k := 2) hsp (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  have ha3 := evalIntRV_and32_any (bas := .b) hsh (evalIntRV_const _ _ _ 7)
  have hor := evalIntRV_or32_any (bas := .b) ha1 ha2
  have hxr := evalIntRV_xor32_any (bas := .b) hor ha3
  rw [hxr, Option.some.injEq]
  have hfin : ∀ n : Fin 256,
      (((n.val &&& 248) ||| (n.val &&& 7)) ^^^ (((n.val / 8) / 4) &&& 7)) = swiz8OfTc n.val := by decide
  have hv' : ((v : ℤ) % 2 ^ 32).toNat = v := by omega
  have hq' : ((((v / 8 : ℕ) : ℤ) / 2 ^ 2) % 2 ^ 32).toNat = (v / 8) / 4 := by omega
  have hm248 : ((248 : ℤ) % 2 ^ 32).toNat = 248 := by decide
  have hm7 : ((7 : ℤ) % 2 ^ 32).toNat = 7 := by decide
  rw [hv', hq', hm248, hm7]
  have hlt1 : (((v &&& 248) ||| (v &&& 7) : ℕ) : ℤ) % 2 ^ 32 = (((v &&& 248) ||| (v &&& 7)) : ℕ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ n : Fin 256, (n.val &&& 248) ||| (n.val &&& 7) < 256 := by decide
    exact_mod_cast lt_trans (this ⟨v, hv⟩) (by decide : 256 < 2 ^ 32)
  have hlt2 : ((((v / 8) / 4 &&& 7 : ℕ) : ℤ)) % 2 ^ 32 = (((v / 8) / 4 &&& 7) : ℕ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ k : Fin 32, (k.val / 4) &&& 7 < 8 := by decide
    exact_mod_cast lt_trans (this ⟨v / 8, by omega⟩) (by decide : 8 < 2 ^ 32)
  have hlt248 : ((v &&& 248 : ℕ) : ℤ) % 2 ^ 32 = ((v &&& 248 : ℕ) : ℤ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ n : Fin 256, n.val &&& 248 < 256 := by decide
    exact_mod_cast lt_trans (this ⟨v, hv⟩) (by decide : 256 < 2 ^ 32)
  have hlt7 : ((v &&& 7 : ℕ) : ℤ) % 2 ^ 32 = ((v &&& 7 : ℕ) : ℤ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ n : Fin 256, n.val &&& 7 < 8 := by decide
    exact_mod_cast lt_trans (this ⟨v, hv⟩) (by decide : 8 < 2 ^ 32)
  rw [hlt248, hlt7, Int.toNat_natCast, Int.toNat_natCast, hlt1, hlt2, Int.toNat_natCast, Int.toNat_natCast]
  exact_mod_cast hfin ⟨v, hv⟩

theorem evalIntRV_swiz8_core_shl {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tc tsplit : SymTerm} {v : ℕ}
    (htc : evalIntRV rv env M tc = some (v : ℤ))
    (hsp : evalIntRV rv env M tsplit = some ((v / 8 : ℕ) : ℤ)) (hv : v < 256) :
    evalIntRV rv env M
      (.app2 (.ibin .xor ⟨.b, .w32⟩)
        (.app2 (.ibin .or ⟨.b, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tsplit (.const 3)) (.const 248))
          (.app2 (.ibin .and ⟨.b, .w32⟩) tc (.const 7)))
        (.app2 (.ibin .and ⟨.b, .w32⟩)
          (.app2 (.shr ⟨.u, .w32⟩) tsplit (.const 2))
          (.const 7))) = some (swiz8OfTc v : ℤ) := by
  have hsl := evalIntRV_shl32_exact (bas := .b) (k := 3) hsp (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
  have ha1 := evalIntRV_and32_any (bas := .b) hsl (evalIntRV_const _ _ _ 248)
  have ha2 := evalIntRV_and32_any (bas := .b) htc (evalIntRV_const _ _ _ 7)
  have hsh := evalIntRV_shr_u32 (k := 2) hsp (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  have ha3 := evalIntRV_and32_any (bas := .b) hsh (evalIntRV_const _ _ _ 7)
  have hor := evalIntRV_or32_any (bas := .b) ha1 ha2
  have hxr := evalIntRV_xor32_any (bas := .b) hor ha3
  rw [hxr, Option.some.injEq]
  have hfin : ∀ n : Fin 256,
      ((((((n.val / 8) * 8) &&& 248) ||| (n.val &&& 7)) ^^^ (((n.val / 8) / 4) &&& 7))) = swiz8OfTc n.val := by decide
  have hv1 : ((((v / 8 : ℕ) : ℤ) * 2 ^ 3) % 2 ^ 32).toNat = (v / 8) * 8 := by omega
  have hv2 : ((v : ℤ) % 2 ^ 32).toNat = v := by omega
  have hq : ((((v / 8 : ℕ) : ℤ) / 2 ^ 2) % 2 ^ 32).toNat = (v / 8) / 4 := by omega
  have hm248 : ((248 : ℤ) % 2 ^ 32).toNat = 248 := by decide
  have hm7 : ((7 : ℤ) % 2 ^ 32).toNat = 7 := by decide
  rw [hv1, hv2, hq, hm248, hm7]
  have hlt248 : (((v / 8) * 8 &&& 248 : ℕ) : ℤ) % 2 ^ 32 = (((v / 8) * 8 &&& 248 : ℕ) : ℤ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ n : Fin 256, (n.val / 8) * 8 &&& 248 < 256 := by decide
    exact_mod_cast lt_trans (this ⟨v, hv⟩) (by decide : 256 < 2 ^ 32)
  have hlt7 : ((v &&& 7 : ℕ) : ℤ) % 2 ^ 32 = ((v &&& 7 : ℕ) : ℤ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ n : Fin 256, n.val &&& 7 < 8 := by decide
    exact_mod_cast lt_trans (this ⟨v, hv⟩) (by decide : 8 < 2 ^ 32)
  have hlt1 : (((((v / 8) * 8 &&& 248) ||| (v &&& 7)) : ℕ) : ℤ) % 2 ^ 32 =
      ((((v / 8) * 8 &&& 248) ||| (v &&& 7)) : ℕ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ n : Fin 256, ((n.val / 8) * 8 &&& 248) ||| (n.val &&& 7) < 256 := by decide
    exact_mod_cast lt_trans (this ⟨v, hv⟩) (by decide : 256 < 2 ^ 32)
  have hlt2 : (((((v / 8) / 4 &&& 7) : ℕ) : ℤ)) % 2 ^ 32 = (((v / 8) / 4 &&& 7) : ℕ) := by
    apply Int.emod_eq_of_lt (Int.natCast_nonneg _)
    have : ∀ k : Fin 32, (k.val / 4) &&& 7 < 8 := by decide
    exact_mod_cast lt_trans (this ⟨v / 8, by omega⟩) (by decide : 8 < 2 ^ 32)
  rw [hlt248, hlt7, Int.toNat_natCast, Int.toNat_natCast, hlt1, hlt2, Int.toNat_natCast, Int.toNat_natCast]
  exact_mod_cast hfin ⟨v, hv⟩

theorem evalIntRV_swiz8_d1 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {tsplit : SymTerm} {v : ℕ}
    (hsp : evalIntRV rv env M tsplit = some ((v / 8 : ℕ) : ℤ)) (hv : v < 256) :
    evalIntRV rv env M
      (.app3 .selp
        (.app2 (.setp .eq ⟨bas, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) tsplit (.const 1))
          (.const 1))
        (.const 248) (.const 264)) = some (swiz8D1 v : ℤ) := by
  have ha := evalIntRV_and32_any (bas := .b) hsp (evalIntRV_const _ _ _ 1)
  have hv1 : (((v / 8 : ℕ) : ℤ) % 2 ^ 32).toNat = v / 8 := by omega
  have hm1 : ((1 : ℤ) % 2 ^ 32).toNat = 1 := by decide
  rw [hv1, hm1] at ha
  have hlt2 : ((v / 8) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
  have hcmp := evalIntRV_setp_eq_w32 (bas := bas) ha (evalIntRV_const _ _ _ 1) (by omega) (by decide)
  dsimp only [swiz8D1]
  by_cases h1 : ((v / 8) &&& 1) = 1
  · simp only [h1, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_true hcmp]; rfl
  · simp only [h1, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_false hcmp (by decide)]; rfl

theorem evalIntRV_swiz8_d2 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {tsplit : SymTerm} {v : ℕ}
    (hsp : evalIntRV rv env M tsplit = some ((v / 8 : ℕ) : ℤ)) (hv : v < 256) :
    evalIntRV rv env M
      (.app3 .selp
        (.app2 (.setp .eq ⟨bas, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) tsplit (.const 2))
          (.const 0))
        (.const 528) (.const 496)) = some (swiz8D2 v : ℤ) := by
  have ha := evalIntRV_and32_any (bas := .b) hsp (evalIntRV_const _ _ _ 2)
  have hv1 : (((v / 8 : ℕ) : ℤ) % 2 ^ 32).toNat = v / 8 := by omega
  have hm2 : ((2 : ℤ) % 2 ^ 32).toNat = 2 := by decide
  rw [hv1, hm2] at ha
  have hlt4 : ((v / 8) &&& 2) < 4 := by
    have : ∀ k : Fin 32, k.val &&& 2 < 4 := by decide
    exact this ⟨v / 8, by omega⟩
  have hcmp := evalIntRV_setp_eq_w32 (bas := bas) ha (evalIntRV_const _ _ _ 0) (by omega) (by decide)
  dsimp only [swiz8D2]
  by_cases h0 : ((v / 8) &&& 2) = 0
  · simp only [h0, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_true hcmp]; rfl
  · simp only [h0, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_false hcmp (by decide)]; rfl

theorem evalIntRV_swiz8_read_d1 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {tMod32 : SymTerm} {t : ℕ}
    (hm : evalIntRV rv env M tMod32 = some ((t % 32 : ℕ) : ℤ)) (ht : t < 256) :
    evalIntRV rv env M
      (.app3 .selp
        (.app2 (.setp .eq ⟨bas, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) tMod32 (.const 1))
          (.const 1))
        (.const 992) (.const 1056)) =
      some ((if ((t % 32) &&& 1) = 1 then 992 else 1056 : ℕ) : ℤ) := by
  have ha := evalIntRV_and32_any (bas := .b) hm (evalIntRV_const _ _ _ 1)
  have hv1 : (((t % 32 : ℕ) : ℤ) % 2 ^ 32).toNat = t % 32 := by omega
  have hm1 : ((1 : ℤ) % 2 ^ 32).toNat = 1 := by decide
  rw [hv1, hm1] at ha
  have hlt2 : ((t % 32) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
  have hcmp := evalIntRV_setp_eq_w32 (bas := bas) ha (evalIntRV_const _ _ _ 1) (by omega) (by decide)
  by_cases h1 : ((t % 32) &&& 1) = 1
  · simp only [h1, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_true hcmp]; rfl
  · simp only [h1, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_false hcmp (by decide)]; rfl

theorem evalIntRV_swiz8_read_d2 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {tMod32 : SymTerm} {t : ℕ}
    (hm : evalIntRV rv env M tMod32 = some ((t % 32 : ℕ) : ℤ)) (ht : t < 256) :
    evalIntRV rv env M
      (.app3 .selp
        (.app2 (.setp .eq ⟨bas, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩) tMod32 (.const 2))
          (.const 0))
        (.const 2112) (.const 1984)) =
      some ((if ((t % 32) &&& 2) = 0 then 2112 else 1984 : ℕ) : ℤ) := by
  have ha := evalIntRV_and32_any (bas := .b) hm (evalIntRV_const _ _ _ 2)
  have hv1 : (((t % 32 : ℕ) : ℤ) % 2 ^ 32).toNat = t % 32 := by omega
  have hm2 : ((2 : ℤ) % 2 ^ 32).toNat = 2 := by decide
  rw [hv1, hm2] at ha
  have hlt4 : ((t % 32) &&& 2) < 4 := by
    have : ∀ k : Fin 32, k.val &&& 2 < 4 := by decide
    exact this ⟨t % 32, by omega⟩
  have hcmp := evalIntRV_setp_eq_w32 (bas := bas) ha (evalIntRV_const _ _ _ 0) (by omega) (by decide)
  by_cases h0 : ((t % 32) &&& 2) = 0
  · simp only [h0, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_true hcmp]; rfl
  · simp only [h0, ↓reduceIte] at hcmp ⊢
    rw [evalIntRV, evalRunVal_selp_false hcmp (by decide)]; rfl

theorem evalIntRV_swiz8_eq_zero_of_ne {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {wAddr rAddr : SymTerm} {tc t cj ck : ℕ}
    (hw : evalIntRV rv env M wAddr = some (swiz8WriteAddr tc cj : ℤ))
    (hr : evalIntRV rv env M rAddr = some (swiz8ChunkAddr t ck : ℤ))
    (htc : tc < 256) (ht : t < 256) (hcj : cj < 8) (hck : ck < 8) (hne : cj ≠ ck) :
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) wAddr rAddr) = some 0 := by
  have ⟨h1, h2⟩ := swiz8WriteAddr_range tc htc cj hcj
  have ⟨h3, h4⟩ := swiz8ChunkAddr_range t ht ck hck
  have h := evalIntRV_setp_s64 (c := .eq) hw hr
  rw [toSigned_w64_of_lt (by omega), toSigned_w64_of_lt (by omega)] at h
  have hneq : (swiz8WriteAddr tc cj : ℤ) ≠ (swiz8ChunkAddr t ck : ℤ) := by omega
  simpa [Cmp.eval, hneq] using h

theorem evalIntRV_swiz8_eq_one_match {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {wAddr rAddr : SymTerm} {t c : ℕ}
    (hw : evalIntRV rv env M wAddr = some (swiz8WriteAddr ((t % 32) * 8 + t / 32) c : ℤ))
    (hr : evalIntRV rv env M rAddr = some (swiz8ChunkAddr t c : ℤ))
    (ht : t < 256) (hc : c < 8) :
    evalIntRV rv env M (.app2 (.setp .eq ⟨.s, .w64⟩) wAddr rAddr) = some 1 := by
  rw [swiz8WriteAddr_eq_chunk t ht c hc] at hw
  have ⟨_, h4⟩ := swiz8ChunkAddr_range t ht c hc
  have h := evalIntRV_setp_s64 (c := .eq) hw hr
  rw [toSigned_w64_of_lt (by omega)] at h
  simpa [Cmp.eval] using h

theorem evalIntRV_swiz8_shr_direct {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {rAddr : SymTerm} {t c : ℕ}
    (hr : evalIntRV rv env M rAddr = some (swiz8ChunkAddr t c : ℤ))
    (ht : t < 256) (hc : c < 8) :
    evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) rAddr (.const 2)) =
      some ((swiz8ChunkAddr t c >>> 2 : ℕ) : ℤ) := by
  have ⟨_, hhi⟩ := swiz8ChunkAddr_range t ht c hc
  have h := evalIntRV_shr_u32 (k := 2) hr (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  rw [h, Option.some.injEq, Nat.shiftRight_eq_div_pow]; omega

theorem evalIntRV_swiz8_shr_sub4096 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {rAddr : SymTerm} {t c : ℕ}
    (hr : evalIntRV rv env M rAddr = some (swiz8ChunkAddr t c : ℤ))
    (ht : t < 256) (hc4 : 4 ≤ c) (hc : c < 8) :
    evalIntRV rv env M (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨bas, .w32⟩) rAddr (.const 4096)) (.const 2)) =
      some (((swiz8ChunkAddr t c - 4096) >>> 2 : ℕ) : ℤ) := by
  have ⟨hlo, hhi⟩ := swiz8ChunkAddr_range t ht c hc
  have hs := evalIntRV_sub32_exact (bas := bas) hr (evalIntRV_const _ _ _ 4096) (by omega) (by omega)
  have h := evalIntRV_shr_u32 (k := 2) hs (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  rw [h, Option.some.injEq, Nat.shiftRight_eq_div_pow]; omega

theorem evalIntRV_swiz8_shr_xor {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {v xr : ℕ}
    (hx : evalIntRV rv env M x = some (v : ℤ)) (hv : v < 2 ^ 32) (hxr : xr < 2 ^ 32) :
    evalIntRV rv env M (.app2 (.ibin .xor ⟨.u, .w32⟩) x (.const (xr : ℤ))) =
      some (((v ^^^ xr : ℕ) : ℤ)) := by
  have h := evalIntRV_xor32_any (bas := .u) hx (evalIntRV_const _ _ _ (xr : ℤ))
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hv), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hxr), Int.toNat_natCast] at h
  exact h

theorem evalIntRV_swiz8Inv_match_direct {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {t c : ℕ}
    (hx : evalIntRV rv env M x = some (((swiz8ChunkAddr t c >>> 2) ^^^ swiz8ChunkXor c : ℕ) : ℤ))
    (ht : t < 256) (hc : c < 8) :
    evalIntRV rv env M (swiz8InvTerm x) = some (((t % 32) * 8 + t / 32 : ℕ) : ℤ) := by
  have ⟨_, hhi⟩ := swiz8ChunkAddr_range t ht c hc
  have hlt : (swiz8ChunkAddr t c >>> 2) ^^^ swiz8ChunkXor c < 2 ^ 32 := by
    apply Nat.xor_lt_two_pow
    · rw [Nat.shiftRight_eq_div_pow]; omega
    · dsimp only [swiz8ChunkXor]; split_ifs <;> omega
  have h := evalIntRV_swiz8Inv_any hx (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  rw [Int.toNat_natCast, swiz8Inv_chunk_direct t ht c hc] at h
  exact h

theorem evalIntRV_swiz8Inv_match_direct_noxor {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {t c : ℕ}
    (hx : evalIntRV rv env M x = some ((swiz8ChunkAddr t c >>> 2 : ℕ) : ℤ))
    (hxr0 : swiz8ChunkXor c = 0) (ht : t < 256) (hc : c < 8) :
    evalIntRV rv env M (swiz8InvTerm x) = some (((t % 32) * 8 + t / 32 : ℕ) : ℤ) :=
  evalIntRV_swiz8Inv_match_direct (by simpa [hxr0] using hx) ht hc

theorem evalIntRV_swiz8Inv_match_sub4096 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {t c : ℕ}
    (hx : evalIntRV rv env M x = some ((((swiz8ChunkAddr t c - 4096) >>> 2) ^^^ swiz8ChunkXor c : ℕ) : ℤ))
    (ht : t < 256) (hc4 : 4 ≤ c) (hc : c < 8) :
    evalIntRV rv env M (swiz8InvTerm x) = some (((t % 32) * 8 + t / 32 : ℕ) : ℤ) := by
  have ⟨_, hhi⟩ := swiz8ChunkAddr_range t ht c hc
  have hlt : ((swiz8ChunkAddr t c - 4096) >>> 2) ^^^ swiz8ChunkXor c < 2 ^ 32 := by
    apply Nat.xor_lt_two_pow
    · rw [Nat.shiftRight_eq_div_pow]; omega
    · dsimp only [swiz8ChunkXor]; split_ifs <;> omega
  have h := evalIntRV_swiz8Inv_any hx (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  rw [Int.toNat_natCast, swiz8Inv_chunk_sub4096 t ht c hc4 hc] at h
  exact h

theorem evalIntRV_swiz8Inv_match_sub4096_noxor {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {x : SymTerm} {t c : ℕ}
    (hx : evalIntRV rv env M x = some (((swiz8ChunkAddr t c - 4096) >>> 2 : ℕ) : ℤ))
    (hxr0 : swiz8ChunkXor c = 0) (ht : t < 256) (hc4 : 4 ≤ c) (hc : c < 8) :
    evalIntRV rv env M (swiz8InvTerm x) = some (((t % 32) * 8 + t / 32 : ℕ) : ℤ) :=
  evalIntRV_swiz8Inv_match_sub4096 (by simpa [hxr0] using hx) ht hc4 hc

structure Slse8Ctx (rv : RunVal 𝕜) (env : Var → Option (Val 𝕜)) (M : Mem 𝕜)
    (L : Launch 𝕜) (cid : Dim3) (t : ℕ)
    (tAct tRb16 tMaxIdx tNs tSeq tBmem tMod32 tAddr0 : SymTerm)
    (rb mx ns seq bMem maxS : ℤ) : Prop where
  he : EnvAgrees L cid t env
  ht_lt : t < 256
  hact : evalIntRV rv env M tAct = some 1
  hrb16 : evalIntRV rv env M tRb16 = some rb
  hmx : evalIntRV rv env M tMaxIdx = some mx
  hns : evalIntRV rv env M tNs = some ns
  hseq : evalIntRV rv env M tSeq = some seq
  hbmem : evalIntRV rv env M tBmem = some bMem
  hmod32 : evalIntRV rv env M tMod32 = some ((t % 32 : ℕ) : ℤ)
  haddr0 : evalIntRV rv env M tAddr0 = some (swiz8ChunkAddr t 0 : ℤ)
  hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64))
  hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hp112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64))
  hrow0 : 0 ≤ rb + ((t / 32 : ℕ) : ℤ)
  hrow_lt : rb + ((t / 32 : ℕ) : ℤ) < mx
  hmx_lt : mx < 2 ^ 31
  hns0 : 0 ≤ ns
  hns_lt : ns < 2 ^ 31
  hseq_pos : 0 < seq
  hmaxS0 : 0 ≤ maxS
  hmaxS_le : maxS ≤ 256
  hLSE : ∀ (s : ℕ), (s : ℤ) < ns →
    let p := paramInt L 72 .w64 +
      ((s : ℤ) * signedBits .w64 (paramInt L 96 .w64) +
       ((rb + ((t / 32 : ℕ) : ℤ)) / seq) * signedBits .w64 (paramInt L 104 .w64) +
       ((rb + ((t / 32 : ℕ) : ℤ)) % seq) +
       bMem * signedBits .w64 (paramInt L 112 .w64)) * 4
    0 ≤ p ∧ p < 2 ^ 64 ∧ ∃ x : ExtReal 𝕜, M.load p.toNat .w32 = some (.num .fp32 x)

theorem Slse8Ctx.eval_split0 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ}
    {tAct tRb16 tMaxIdx tNs tSeq tBmem tMod32 tAddr0 : SymTerm}
    {rb mx ns seq bMem maxS : ℤ}
    (C : Slse8Ctx rv env M L cid t tAct tRb16 tMaxIdx tNs tSeq tBmem tMod32 tAddr0 rb mx ns seq bMem maxS)
    (h32 : 32 ≤ maxS) :
    evalIntRV rv env M tMod32 = some ((t % 32 : ℕ) : ℤ) ∧
      0 ≤ ((t % 32 : ℕ) : ℤ) ∧ ((t % 32 : ℕ) : ℤ) < maxS :=
  ⟨C.hmod32, by omega, by omega⟩

theorem Slse8Ctx.eval_split_off {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ}
    {tAct tRb16 tMaxIdx tNs tSeq tBmem tMod32 tAddr0 : SymTerm}
    {rb mx ns seq bMem maxS : ℤ}
    (C : Slse8Ctx rv env M L cid t tAct tRb16 tMaxIdx tNs tSeq tBmem tMod32 tAddr0 rb mx ns seq bMem maxS)
    (k32 : ℕ) (hk : (k32 : ℤ) + 32 ≤ maxS) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) tMod32 (.const (k32 : ℤ))) =
      some (((t % 32 + k32 : ℕ) : ℤ)) ∧
      0 ≤ (((t % 32 + k32 : ℕ) : ℤ)) ∧ (((t % 32 + k32 : ℕ) : ℤ)) < maxS := by
  have h := evalIntRV_add32_exact (bas := .s) C.hmod32 (evalIntRV_const _ _ _ (k32 : ℤ))
    (by omega) (by have := C.hmaxS_le; omega)
  exact ⟨by rw [h, Option.some.injEq]; push_cast; ring, by omega, by omega⟩

theorem Slse8Ctx.fsetp_num_exists {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {readE : SymTerm} {x : ExtReal 𝕜}
    (hread : evalRunVal rv env M readE = some (.num .fp32 x)) :
    ∃ b : Bool,
      evalIntRV rv env M (.app2 (.fsetp .ne true .f32 false) readE (.const 4286578688)) =
        some (if b then 1 else 0) :=
  Slse16Ctx.fsetp_num_exists hread

theorem evalIntRV_lse_accum_addr_bshi8 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ}
    {tRb16 tRowLoc tSeq tBmem tSplitLoc : SymTerm} {rb rl seq bMem s : ℤ}
    (he : EnvAgrees L cid t env)
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (hp112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64)))
    (hrb : evalIntRV rv env M tRb16 = some rb)
    (hrl : evalIntRV rv env M tRowLoc = some rl)
    (hseq : evalIntRV rv env M tSeq = some seq)
    (hbmem : evalIntRV rv env M tBmem = some bMem)
    (hsp : evalIntRV rv env M tSplitLoc = some s)
    (hrow0 : 0 ≤ rb + rl) (hrow31 : rb + rl < 2 ^ 31)
    (hseq0 : 0 < seq) (hs0 : 0 ≤ s) (hs31 : s < 2 ^ 31) :
    let rowE := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tRb16 tRowLoc
    let srowE := SymTerm.app3 .selp (.app2 (.zcmp .le) (.const 2147483648) rowE)
      (.app2 (.zbin .sub .int) rowE (.const 4294967296)) rowE
    let hE := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) srowE tSeq)
    let iE := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) srowE tSeq)
    let bTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 112 .w64)) tBmem
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) tSplitLoc)
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64)) hE
    evalIntRV rv env M
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
        (.app2 (.shl ⟨.b, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) bTerm sTerm) hTerm) iE)
          (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         ((rb + rl) / seq) * signedBits .w64 (paramInt L 104 .w64) +
         ((rb + rl) % seq) +
         bMem * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64) := by
  have hrow := evalIntRV_add32_exact (bas := .s) hrb hrl hrow0 (by omega)
  have hsrow := evalIntRV_signed32_selp hrow
  rw [toSigned_w32_of_lt hrow31] at hsrow
  have hq_nn : 0 ≤ (rb + rl) / seq := Int.ediv_nonneg hrow0 (by omega)
  have hq_lt : (rb + rl) / seq < 2 ^ 31 := lt_of_le_of_lt (Int.ediv_le_self _ hrow0) hrow31
  have hr_nn : 0 ≤ (rb + rl) % seq := Int.emod_nonneg _ (by omega)
  have hr_lt : (rb + rl) % seq < 2 ^ 31 := by
    have hd := Int.emod_add_mul_ediv (rb + rl) seq
    have hm : 0 ≤ seq * ((rb + rl) / seq) := mul_nonneg (by omega) hq_nn
    omega
  have hh := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_ediv hsrow hseq) hq_nn hq_lt
  have hi := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_emod hsrow hseq) hr_nn hr_lt
  have hs64 := evalIntRV_cvt_s32_64 (ds := true) hsp hs0 hs31
  have hbT := evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp112) hbmem
  have hsT := evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp96) hs64
  have hhT := evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp104) hh
  have ha1 := evalIntRV_add64 (bas := .s) hbT hsT
  have ha2 := evalIntRV_add64 (bas := .s) ha1 hhT
  have ha3 := evalIntRV_add64 (bas := .s) ha2 hi
  have hsh := evalIntRV_shl64 (bas := .b) (k := 2) ha3 (evalIntRV_const _ _ _ 2) (by decide)
  have htot := evalIntRV_add64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp72) hsh
  dsimp only; rw [htot, Option.some.injEq]
  set s96 := signedBits .w64 (paramInt L 96 .w64)
  set s104 := signedBits .w64 (paramInt L 104 .w64)
  set s112 := signedBits .w64 (paramInt L 112 .w64)
  obtain ⟨k96, hk96⟩ := signedBits_w64_exists (paramInt L 96 .w64)
  obtain ⟨k104, hk104⟩ := signedBits_w64_exists (paramInt L 104 .w64)
  obtain ⟨k112, hk112⟩ := signedBits_w64_exists (paramInt L 112 .w64)
  change paramInt L 96 .w64 = s96 + k96 * 2 ^ 64 at hk96
  change paramInt L 104 .w64 = s104 + k104 * 2 ^ 64 at hk104
  change paramInt L 112 .w64 = s112 + k112 * 2 ^ 64 at hk112
  simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(bMem * k112 + s * k96 + ((rb + rl) / seq) * k104) * 4, ?_⟩)
  rw [hk96, hk104, hk112]; ring

theorem evalIntRV_lse_accum_addr_hbis8 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {L : Launch 𝕜} {cid : Dim3} {t : ℕ}
    {tRb16 tRowLoc tSeq tBmem tSplitLoc : SymTerm} {rb rl seq bMem s : ℤ}
    (he : EnvAgrees L cid t env)
    (hp72 : MemRead.load L.param 72 .w64 = some (.int (paramInt L 72 .w64)))
    (hp96 : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64)))
    (hp104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64)))
    (hp112 : MemRead.load L.param 112 .w64 = some (.int (paramInt L 112 .w64)))
    (hrb : evalIntRV rv env M tRb16 = some rb)
    (hrl : evalIntRV rv env M tRowLoc = some rl)
    (hseq : evalIntRV rv env M tSeq = some seq)
    (hbmem : evalIntRV rv env M tBmem = some bMem)
    (hsp : evalIntRV rv env M tSplitLoc = some s)
    (hrow0 : 0 ≤ rb + rl) (hrow31 : rb + rl < 2 ^ 31)
    (hseq0 : 0 < seq) (hs0 : 0 ≤ s) (hs31 : s < 2 ^ 31) :
    let rowE := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) tRb16 tRowLoc
    let srowE := SymTerm.app3 .selp (.app2 (.zcmp .le) (.const 2147483648) rowE)
      (.app2 (.zbin .sub .int) rowE (.const 4294967296)) rowE
    let hE := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .ediv .int) srowE tSeq)
    let iE := SymTerm.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.zbin .emod .int) srowE tSeq)
    let bTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 112 .w64)) tBmem
    let sTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) tSplitLoc)
    let hTerm := SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64)) hE
    evalIntRV rv env M
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64))
        (.app2 (.shl ⟨.b, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) hTerm bTerm) iE) sTerm)
          (.const 2))) =
      some ((paramInt L 72 .w64 +
        (s * signedBits .w64 (paramInt L 96 .w64) +
         ((rb + rl) / seq) * signedBits .w64 (paramInt L 104 .w64) +
         ((rb + rl) % seq) +
         bMem * signedBits .w64 (paramInt L 112 .w64)) * 4) % 2 ^ 64) := by
  have hrow := evalIntRV_add32_exact (bas := .s) hrb hrl hrow0 (by omega)
  have hsrow := evalIntRV_signed32_selp hrow
  rw [toSigned_w32_of_lt hrow31] at hsrow
  have hq_nn : 0 ≤ (rb + rl) / seq := Int.ediv_nonneg hrow0 (by omega)
  have hq_lt : (rb + rl) / seq < 2 ^ 31 := lt_of_le_of_lt (Int.ediv_le_self _ hrow0) hrow31
  have hr_nn : 0 ≤ (rb + rl) % seq := Int.emod_nonneg _ (by omega)
  have hr_lt : (rb + rl) % seq < 2 ^ 31 := by
    have hd := Int.emod_add_mul_ediv (rb + rl) seq
    have hm : 0 ≤ seq * ((rb + rl) / seq) := mul_nonneg (by omega) hq_nn
    omega
  have hh := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_ediv hsrow hseq) hq_nn hq_lt
  have hi := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_emod hsrow hseq) hr_nn hr_lt
  have hs64 := evalIntRV_cvt_s32_64 (ds := true) hsp hs0 hs31
  have hbT := evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp112) hbmem
  have hsT := evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp96) hs64
  have hhT := evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp104) hh
  have ha1 := evalIntRV_add64 (bas := .s) hhT hbT
  have ha2 := evalIntRV_add64 (bas := .s) ha1 hi
  have ha3 := evalIntRV_add64 (bas := .s) ha2 hsT
  have hsh := evalIntRV_shl64 (bas := .b) (k := 2) ha3 (evalIntRV_const _ _ _ 2) (by decide)
  have htot := evalIntRV_add64 (bas := .s) (evalIntRV_env_param (rv := rv) he M hp72) hsh
  dsimp only; rw [htot, Option.some.injEq]
  set s96 := signedBits .w64 (paramInt L 96 .w64)
  set s104 := signedBits .w64 (paramInt L 104 .w64)
  set s112 := signedBits .w64 (paramInt L 112 .w64)
  obtain ⟨k96, hk96⟩ := signedBits_w64_exists (paramInt L 96 .w64)
  obtain ⟨k104, hk104⟩ := signedBits_w64_exists (paramInt L 104 .w64)
  obtain ⟨k112, hk112⟩ := signedBits_w64_exists (paramInt L 112 .w64)
  change paramInt L 96 .w64 = s96 + k96 * 2 ^ 64 at hk96
  change paramInt L 104 .w64 = s104 + k104 * 2 ^ 64 at hk104
  change paramInt L 112 .w64 = s112 + k112 * 2 ^ 64 at hk112
  simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨(((rb + rl) / seq) * k104 + bMem * k112 + s * k96) * 4, ?_⟩)
  rw [hk96, hk104, hk112]; ring

theorem swiz8ChunkAddr_add_d1 : ∀ t : Nat, t < 256 → ∀ c : Nat, c < 4 → c % 2 = 0 →
    swiz8ChunkAddr t c + (if ((t % 32) &&& 1) = 1 then 992 else 1056) = swiz8ChunkAddr t (c + 1) := by
  intro t ht c hc hev
  have : ∀ (n : Fin 256) (k : Fin 4), k.val % 2 = 0 →
      swiz8ChunkAddr n.val k.val + (if ((n.val % 32) &&& 1) = 1 then 992 else 1056) = swiz8ChunkAddr n.val (k.val + 1) := by decide
  exact this ⟨t, ht⟩ ⟨c, hc⟩ hev

theorem swiz8ChunkAddr_add_d2 : ∀ t : Nat, t < 256 → ∀ c : Nat, c < 2 →
    swiz8ChunkAddr t c + (if ((t % 32) &&& 2) = 0 then 2112 else 1984) = swiz8ChunkAddr t (c + 2) := by
  intro t ht c hc
  have : ∀ (n : Fin 256) (k : Fin 2), swiz8ChunkAddr n.val k.val + (if ((n.val % 32) &&& 2) = 0 then 2112 else 1984) =
      swiz8ChunkAddr n.val (k.val + 2) := by decide
  exact this ⟨t, ht⟩ ⟨c, hc⟩

theorem swiz8ChunkAddr_add_4096 : ∀ t : Nat, t < 256 → ∀ c : Nat, c < 4 →
    swiz8ChunkAddr t c + 4096 = swiz8ChunkAddr t (c + 4) := by
  intro t ht c hc
  have : ∀ (n : Fin 256) (k : Fin 4), swiz8ChunkAddr n.val k.val + 4096 = swiz8ChunkAddr n.val (k.val + 4) := by decide
  exact this ⟨t, ht⟩ ⟨c, hc⟩

theorem evalIntRV_swiz8_chunk_add_d1 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas basCmp : Basic} {aBase tMod32 : SymTerm} {t c : ℕ}
    (ha : evalIntRV rv env M aBase = some (swiz8ChunkAddr t c : ℤ))
    (hm : evalIntRV rv env M tMod32 = some ((t % 32 : ℕ) : ℤ)) (ht : t < 256) (hc : c < 4) (hev : c % 2 = 0) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩) aBase
      (.app3 .selp (.app2 (.setp .eq ⟨basCmp, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tMod32 (.const 1)) (.const 1))
        (.const 992) (.const 1056))) = some (swiz8ChunkAddr t (c + 1) : ℤ) := by
  have hd1 := evalIntRV_swiz8_read_d1 (bas := basCmp) hm ht
  have ⟨_, hhi⟩ := swiz8ChunkAddr_range t ht c (by omega)
  have h := evalIntRV_add32_exact (bas := bas) ha hd1 (by omega) (by split_ifs <;> omega)
  rw [h, Option.some.injEq]; exact_mod_cast swiz8ChunkAddr_add_d1 t ht c hc hev

theorem evalIntRV_swiz8_chunk_add_d2 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas basCmp : Basic} {aBase tMod32 : SymTerm} {t c : ℕ}
    (ha : evalIntRV rv env M aBase = some (swiz8ChunkAddr t c : ℤ))
    (hm : evalIntRV rv env M tMod32 = some ((t % 32 : ℕ) : ℤ))
    (ht : t < 256) (hc : c < 2) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩) aBase
      (.app3 .selp (.app2 (.setp .eq ⟨basCmp, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) tMod32 (.const 2)) (.const 0))
        (.const 2112) (.const 1984))) = some (swiz8ChunkAddr t (c + 2) : ℤ) := by
  have hd2 := evalIntRV_swiz8_read_d2 (bas := basCmp) hm ht
  have ⟨_, hhi⟩ := swiz8ChunkAddr_range t ht c (by omega)
  have h := evalIntRV_add32_exact (bas := bas) ha hd2 (by omega) (by split_ifs <;> omega)
  rw [h, Option.some.injEq]; exact_mod_cast swiz8ChunkAddr_add_d2 t ht c hc

theorem evalIntRV_swiz8_chunk_add_4096 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {aBase : SymTerm} {t c : ℕ}
    (ha : evalIntRV rv env M aBase = some (swiz8ChunkAddr t c : ℤ))
    (ht : t < 256) (hc : c < 4) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩) aBase (.const 4096)) =
      some (swiz8ChunkAddr t (c + 4) : ℤ) := by
  have ⟨_, hhi⟩ := swiz8ChunkAddr_range t ht c (by omega)
  have h := evalIntRV_add32_exact (bas := bas) ha (evalIntRV_const _ _ _ 4096) (by omega) (by omega)
  rw [h, Option.some.injEq]; exact_mod_cast swiz8ChunkAddr_add_4096 t ht c hc

theorem evalIntRV_swiz8_write_addr_eq {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {tc c : ℕ}
    (ha : evalIntRV rv env M a = some ((swiz8OfTc tc + (if (c &&& 1) = 1 then swiz8D1 tc else 0) +
      (if (c &&& 2) = 2 then swiz8D2 tc else 0) : ℕ) : ℤ))
    (htc : tc < 256) (hc : c < 4) :
    evalIntRV rv env M (.app2 (.shl ⟨.b, .w32⟩) a (.const 2)) = some (swiz8WriteAddr tc c : ℤ) := by
  have ⟨_, hhi⟩ := swiz8WriteAddr_range tc htc c (by omega)
  have hd4 : (if (c &&& 4) = 4 then 4096 else 0) = 0 := by
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have h := evalIntRV_shl32_exact (bas := .b) (k := 2) ha (evalIntRV_const _ _ _ 2) (by decide)
    (by omega) (by dsimp only [swiz8WriteAddr] at hhi; rw [hd4] at hhi; omega)
  rw [h, Option.some.injEq]; dsimp only [swiz8WriteAddr]; rw [hd4]; push_cast; ring

theorem evalIntRV_swiz8_write_addr_add4096 {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {bas : Basic} {a : SymTerm} {tc c : ℕ}
    (ha : evalIntRV rv env M a = some (swiz8WriteAddr tc c : ℤ))
    (htc : tc < 256) (hc : c < 4) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨bas, .w32⟩) a (.const 4096)) =
      some (swiz8WriteAddr tc (c + 4) : ℤ) := by
  have ⟨_, hhi⟩ := swiz8WriteAddr_range tc htc c (by omega)
  have h := evalIntRV_add32_exact (bas := bas) ha (evalIntRV_const _ _ _ 4096) (by omega) (by omega)
  rw [h, Option.some.injEq]
  have hcase : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hcase with rfl | rfl | rfl | rfl <;> (dsimp only [swiz8WriteAddr]; simp)

theorem evalIntRV_sum_comm_nat {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {x y z : ℕ}
    (ha : evalIntRV rv env M a = some (x : ℤ)) (hb : evalIntRV rv env M b = some (y : ℤ))
    (heq : x + y = z) (hz : z < 2 ^ 31) :
    evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) a b) = some (z : ℤ) := by
  have h := evalIntRV_add32_exact (bas := .s) ha hb (by omega) (by omega)
  rw [h, Option.some.injEq]; omega

theorem evalIntRV_swiz8_row_ok {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tAct tRb16 tRowLoc tMaxIdx : SymTerm} {rb rl mx : ℤ}
    (hact : evalIntRV rv env M tAct = some 1)
    (hrb : evalIntRV rv env M tRb16 = some rb)
    (hrl : evalIntRV rv env M tRowLoc = some rl)
    (hmx : evalIntRV rv env M tMaxIdx = some mx)
    (hrow0 : 0 ≤ rb + rl) (hrow_lt : rb + rl < mx) (hmx_lt : mx < 2 ^ 31) :
    evalIntRV rv env M
      (.app2 (.pbin .and) tAct
        (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) tRb16 tRowLoc) tMaxIdx))) =
      some 1 :=
  evalIntRV_sLSE_row_ok hact hrb hrl hmx hrow0 hrow_lt hmx_lt

theorem evalIntRV_max_s32_preserve_any {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {va vb lo hi : ℤ}
    (ha : evalIntRV rv env M a = some va) (hb : evalIntRV rv env M b = some vb)
    (hva0 : 0 ≤ va) (hva32 : va < 2 ^ 32) (hlo_a : lo ≤ toSigned .w32 va) (hhi_a : toSigned .w32 va < hi)
    (hvb0 : 0 ≤ vb) (hvb32 : vb < 2 ^ 32) (hlo_b : lo ≤ toSigned .w32 vb) (hhi_b : toSigned .w32 vb < hi) :
    ∃ v, evalIntRV rv env M (.app2 (.ibin .max ⟨.s, .w32⟩) a b) = some v ∧
      0 ≤ v ∧ v < 2 ^ 32 ∧ lo ≤ toSigned .w32 v ∧ toSigned .w32 v < hi := by
  have h := evalIntRV_max_s32 ha hb
  have hts : ∀ u : ℤ, 0 ≤ u → u < 2 ^ 32 → toSigned .w32 (toSigned .w32 u % 2 ^ 32) = toSigned .w32 u := by
    intro u hu0 hu32; unfold toSigned; simp only [Width.bits, Nat.reduceSub, Int.reducePow]; split_ifs <;> omega
  refine ⟨max (toSigned .w32 va) (toSigned .w32 vb) % 2 ^ 32, h,
    Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), ?_, ?_⟩
  · by_cases hge : toSigned .w32 va ≥ toSigned .w32 vb
    · rw [max_eq_left hge, hts va hva0 hva32]; exact hlo_a
    · rw [max_eq_right (by omega), hts vb hvb0 hvb32]; exact hlo_b
  · by_cases hge : toSigned .w32 va ≥ toSigned .w32 vb
    · rw [max_eq_left hge, hts va hva0 hva32]; exact hhi_a
    · rw [max_eq_right (by omega), hts vb hvb0 hvb32]; exact hhi_b

theorem evalIntRV_max_s32_preserve_ex {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a b : SymTerm} {lo hi : ℤ}
    (ha : ∃ va, evalIntRV rv env M a = some va ∧ 0 ≤ va ∧ va < 2 ^ 32 ∧ lo ≤ toSigned .w32 va ∧ toSigned .w32 va < hi)
    (hb : ∃ vb, evalIntRV rv env M b = some vb ∧ 0 ≤ vb ∧ vb < 2 ^ 32 ∧ lo ≤ toSigned .w32 vb ∧ toSigned .w32 vb < hi) :
    ∃ v, evalIntRV rv env M (.app2 (.ibin .max ⟨.s, .w32⟩) a b) = some v ∧
      0 ≤ v ∧ v < 2 ^ 32 ∧ lo ≤ toSigned .w32 v ∧ toSigned .w32 v < hi := by
  obtain ⟨va, hva, h1, h2, h3, h4⟩ := ha
  obtain ⟨vb, hvb, h5, h6, h7, h8⟩ := hb
  exact evalIntRV_max_s32_preserve_any hva hvb h1 h2 h3 h4 h5 h6 h7 h8

theorem evalIntRV_xor32_tid_step {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {a : SymTerm} {v mask : ℕ}
    (ha : evalIntRV rv env M a = some (v : ℤ)) (hv : v < 256) (hm : mask < 256) :
    evalIntRV rv env M (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const (mask : ℤ))) =
      some (((v ^^^ mask : ℕ) : ℤ)) := by
  have h := evalIntRV_xor32_any (bas := .b) ha (evalIntRV_const _ _ _ (mask : ℤ))
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast] at h
  exact h

theorem xor_lt256_of_lt {t m : ℕ} (ht : t < 256) (hm : m < 256) : t ^^^ m < 256 :=
  Nat.xor_lt_two_pow (n := 8) (by omega) (by omega)

theorem xor_div16_eq {t m : ℕ} (hm : m < 16) : (t ^^^ m) / 16 = t / 16 := by
  rw [← Nat.shiftRight_eq_div_pow (n := 4), ← Nat.shiftRight_eq_div_pow (n := 4), Nat.shiftRight_xor_distrib]
  have : m >>> 4 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [this, Nat.xor_zero]

theorem xor_div32_eq {t m : ℕ} (hm : m < 32) : (t ^^^ m) / 32 = t / 32 := by
  rw [← Nat.shiftRight_eq_div_pow (n := 5), ← Nat.shiftRight_eq_div_pow (n := 5), Nat.shiftRight_xor_distrib]
  have : m >>> 5 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [this, Nat.xor_zero]

theorem evalIntRV_row_bcast16_leader {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tRow : SymTerm} {off t : ℕ}
    (hrow : evalIntRV rv env M tRow = some ((t / 16 : ℕ) : ℤ))
    (ht : t < 256) (hoff : off % 64 = 0) (hoff_lt : off + 64 < 2 ^ 31) :
    let addr := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))
    let v := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) addr (.const (off : ℤ))
    let p0 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 2)) (.const 1)) (.const 4)
    let p1 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 3)) (.const 1)) (.const 5)
    let p2 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 4)) (.const 1)) (.const 6)
    let p3 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 5)) (.const 1)) (.const 7)
    let tL := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) p0 p1) p2) p3
    evalIntRV rv env M addr = some (((t / 16) * 4 + off : ℕ) : ℤ) ∧
    evalIntRV rv env M tL = some (((t / 16) * 16 : ℕ) : ℤ) := by
  have hsl := evalIntRV_shl32_exact (bas := .b) (k := 2) hrow (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  have haddr := evalIntRV_add32_exact (bas := .s) hsl (evalIntRV_const _ _ _ (off : ℤ)) (by omega) (by omega)
  have haddr' : evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))) =
      some (((t / 16) * 4 + off : ℕ) : ℤ) := by rw [haddr, Option.some.injEq]; push_cast; ring
  refine ⟨haddr', ?_⟩
  set vn : ℕ := ((t / 16) * 4 + off) ^^^ off
  have hvn_lt : vn < 2 ^ 31 := by
    have : (t / 16) * 4 + off < 2 ^ 31 := by omega
    have : off < 2 ^ 31 := by omega
    exact Nat.xor_lt_two_pow (by omega) (by omega)
  have hv := evalIntRV_xor32_any (bas := .u) haddr' (evalIntRV_const _ _ _ (off : ℤ))
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast] at hv
  have hbit : ∀ (k s : ℕ), k ≤ 5 → s ≤ 7 →
      evalIntRV rv env M
        (.app2 (.shl ⟨.u, .w32⟩)
          (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩)
            (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))) (.const (off : ℤ)))
            (.const (k : ℤ))) (.const 1)) (.const (s : ℤ))) =
        some (((((vn >>> k) &&& 1) <<< s : ℕ) : ℤ)) := by
    intro k s hk hs
    have hsh := evalIntRV_shr_u32 (k := k) hv (evalIntRV_const _ _ _ (k : ℤ)) (by omega) (by omega) (by omega)
    have hq : ((vn : ℤ) / 2 ^ k) = ((vn >>> k : ℕ) : ℤ) := by
      rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast (Int.natCast_ediv vn (2 ^ k)).symm
    rw [hq] at hsh
    have ha := evalIntRV_and32_any (bas := .u) hsh (evalIntRV_const _ _ _ 1)
    have hsh_lt : vn >>> k < 2 ^ 31 := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hvn_lt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast] at ha
    have hm1 : ((1 : ℤ) % 2 ^ 32).toNat = 1 := by decide
    rw [hm1] at ha
    have hlt2 : ((vn >>> k) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    have hsl' := evalIntRV_shl32_exact (bas := .u) (k := s) ha (evalIntRV_const _ _ _ (s : ℤ)) (by omega)
      (mul_nonneg (Int.natCast_nonneg _) (by positivity))
      (by have : (2 : ℤ) ^ s ≤ 128 := by exact_mod_cast Nat.pow_le_pow_right (by omega) hs
          nlinarith)
    rw [hsl', Option.some.injEq, Nat.shiftLeft_eq]; push_cast; rfl
  have hp0 := hbit 2 4 (by omega) (by omega)
  have hp1 := hbit 3 5 (by omega) (by omega)
  have hp2 := hbit 4 6 (by omega) (by omega)
  have hp3 := hbit 5 7 (by omega) (by omega)
  have hsh_lt : ∀ k s, s ≤ 7 → (((vn >>> k) &&& 1) <<< s) < 256 := fun k s hs => by
    rw [Nat.shiftLeft_eq]
    have : (vn >>> k) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    have : 2 ^ s ≤ 128 := Nat.pow_le_pow_right (by omega) hs
    nlinarith
  have hx01 := evalIntRV_xor32_any (bas := .u) hp0 hp1
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := hsh_lt 2 4 (by omega); omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := hsh_lt 3 5 (by omega); omega), Int.toNat_natCast] at hx01
  have h01_lt : (((vn >>> 2) &&& 1) <<< 4) ^^^ (((vn >>> 3) &&& 1) <<< 5) < 256 :=
    Nat.xor_lt_two_pow (n := 8) (hsh_lt 2 4 (by omega)) (hsh_lt 3 5 (by omega))
  have hx02 := evalIntRV_xor32_any (bas := .u) hx01 hp2
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := hsh_lt 4 6 (by omega); omega), Int.toNat_natCast] at hx02
  have h02_lt : ((((vn >>> 2) &&& 1) <<< 4) ^^^ (((vn >>> 3) &&& 1) <<< 5)) ^^^ (((vn >>> 4) &&& 1) <<< 6) < 256 :=
    Nat.xor_lt_two_pow (n := 8) h01_lt (hsh_lt 4 6 (by omega))
  have hx03 := evalIntRV_xor32_any (bas := .u) hx02 hp3
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := hsh_lt 5 7 (by omega); omega), Int.toNat_natCast] at hx03
  simp only [Nat.cast_ofNat] at hx03
  rw [hx03, Option.some.injEq]
  exact_mod_cast mviRow16InvOff_eq off hoff (t / 16) (by omega)

theorem evalIntRV_row_bcast8_leader {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {tRow : SymTerm} {off t : ℕ}
    (hrow : evalIntRV rv env M tRow = some ((t / 32 : ℕ) : ℤ))
    (ht : t < 256) (hoff : off % 32 = 0) (hoff_lt : off + 32 < 2 ^ 31) :
    let addr := SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))
    let v := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) addr (.const (off : ℤ))
    let p0 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 2)) (.const 1)) (.const 5)
    let p1 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 3)) (.const 1)) (.const 6)
    let p2 := SymTerm.app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) v (.const 4)) (.const 1)) (.const 7)
    let tL := SymTerm.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .xor ⟨.u, .w32⟩) p0 p1) p2
    evalIntRV rv env M addr = some (((t / 32) * 4 + off : ℕ) : ℤ) ∧
    evalIntRV rv env M tL = some (((t / 32) * 32 : ℕ) : ℤ) := by
  have hsl := evalIntRV_shl32_exact (bas := .b) (k := 2) hrow (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  have haddr := evalIntRV_add32_exact (bas := .s) hsl (evalIntRV_const _ _ _ (off : ℤ)) (by omega) (by omega)
  have haddr' : evalIntRV rv env M (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))) =
      some (((t / 32) * 4 + off : ℕ) : ℤ) := by rw [haddr, Option.some.injEq]; push_cast; ring
  refine ⟨haddr', ?_⟩
  set vn : ℕ := ((t / 32) * 4 + off) ^^^ off
  have hvn_lt : vn < 2 ^ 31 := Nat.xor_lt_two_pow (by omega) (by omega)
  have hv := evalIntRV_xor32_any (bas := .u) haddr' (evalIntRV_const _ _ _ (off : ℤ))
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast] at hv
  have hbit : ∀ (k s : ℕ), k ≤ 4 → s ≤ 7 →
      evalIntRV rv env M
        (.app2 (.shl ⟨.u, .w32⟩)
          (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩)
            (.app2 (.ibin .xor ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) tRow (.const 2)) (.const (off : ℤ))) (.const (off : ℤ)))
            (.const (k : ℤ))) (.const 1)) (.const (s : ℤ))) =
        some (((((vn >>> k) &&& 1) <<< s : ℕ) : ℤ)) := by
    intro k s hk hs
    have hsh := evalIntRV_shr_u32 (k := k) hv (evalIntRV_const _ _ _ (k : ℤ)) (by omega) (by omega) (by omega)
    have hq : ((vn : ℤ) / 2 ^ k) = ((vn >>> k : ℕ) : ℤ) := by
      rw [Nat.shiftRight_eq_div_pow]; exact_mod_cast (Int.natCast_ediv vn (2 ^ k)).symm
    rw [hq] at hsh
    have ha := evalIntRV_and32_any (bas := .u) hsh (evalIntRV_const _ _ _ 1)
    have hsh_lt : vn >>> k < 2 ^ 31 := by rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hvn_lt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast] at ha
    have hm1 : ((1 : ℤ) % 2 ^ 32).toNat = 1 := by decide
    rw [hm1] at ha
    have hlt2 : ((vn >>> k) &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    have hsl' := evalIntRV_shl32_exact (bas := .u) (k := s) ha (evalIntRV_const _ _ _ (s : ℤ)) (by omega)
      (mul_nonneg (Int.natCast_nonneg _) (by positivity))
      (by have : (2 : ℤ) ^ s ≤ 128 := by exact_mod_cast Nat.pow_le_pow_right (by omega) hs
          nlinarith)
    rw [hsl', Option.some.injEq, Nat.shiftLeft_eq]; push_cast; rfl
  have hp0 := hbit 2 5 (by omega) (by omega)
  have hp1 := hbit 3 6 (by omega) (by omega)
  have hp2 := hbit 4 7 (by omega) (by omega)
  have hsh_lt : ∀ k s, s ≤ 7 → (((vn >>> k) &&& 1) <<< s) < 256 := fun k s hs => by
    rw [Nat.shiftLeft_eq]
    have : (vn >>> k) &&& 1 < 2 := by rw [Nat.and_one_is_mod]; omega
    have : 2 ^ s ≤ 128 := Nat.pow_le_pow_right (by omega) hs
    nlinarith
  have hx01 := evalIntRV_xor32_any (bas := .u) hp0 hp1
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := hsh_lt 2 5 (by omega); omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := hsh_lt 3 6 (by omega); omega), Int.toNat_natCast] at hx01
  have h01_lt : (((vn >>> 2) &&& 1) <<< 5) ^^^ (((vn >>> 3) &&& 1) <<< 6) < 256 :=
    Nat.xor_lt_two_pow (n := 8) (hsh_lt 2 5 (by omega)) (hsh_lt 3 6 (by omega))
  have hx02 := evalIntRV_xor32_any (bas := .u) hx01 hp2
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega), Int.toNat_natCast,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := hsh_lt 4 7 (by omega); omega), Int.toNat_natCast] at hx02
  simp only [Nat.cast_ofNat] at hx02
  rw [hx02, Option.some.injEq]
  exact_mod_cast mviRow8Inv_eq off hoff (t / 32) (by omega)

theorem evalIntRV_cutValue_bounds {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M : Mem 𝕜}
    {s : ℕ} {ctaE tidE : SymTerm} {cta lo hi : ℤ} {t' : ℕ}
    (hcta : evalIntRV rv env M ctaE = some cta)
    (htid : evalIntRV rv env M tidE = some (t' : ℤ))
    (hbd : 0 ≤ rv.cuts s cta t' ∧ rv.cuts s cta t' < 2 ^ 32 ∧
      lo ≤ toSigned .w32 (rv.cuts s cta t') ∧ toSigned .w32 (rv.cuts s cta t') < hi) :
    ∃ v, evalIntRV rv env M (.app2 (.cutValue s .w32) ctaE tidE) = some v ∧
      0 ≤ v ∧ v < 2 ^ 32 ∧ lo ≤ toSigned .w32 v ∧ toSigned .w32 v < hi :=
  ⟨rv.cuts s cta t', evalIntRV_cutValue hcta htid, hbd⟩

end Helpers

section Slse8Tactic

private partial def unfoldSymHead8 (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.isConst then
    if let some v ← unfoldDefinition? e then
      return ← unfoldSymHead8 v
  return e

private partial def slse8IntLit? (e : Expr) : MetaM (Option ℤ) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return some (n : ℤ)
  if let some n := e.nat? then return some (n : ℤ)
  match_expr e with
  | Int.ofNat n =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (k : ℤ)
    if let some k := n.nat? then return some (k : ℤ)
    return none
  | Int.negSucc n =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (Int.negSucc k)
    if let some k := n.nat? then return some (Int.negSucc k)
    return none
  | OfNat.ofNat _ n _ =>
    let n ← whnf n
    if let some k := n.rawNatLit? then return some (k : ℤ)
    if let some k := n.nat? then return some (k : ℤ)
    return none
  | Neg.neg _ _ a => return (← slse8IntLit? a).map (- ·)
  | _ => return none

private def proveByDecide8 (ty : Expr) : MetaM Expr := do
  let m ← mkFreshExprMVar ty .syntheticOpaque
  let (rem, _) ← Elab.runTactic m.mvarId! (← `(tactic| decide))
  if !rem.isEmpty then throwError "slse8_eval_mvi: decide failed on {ty}"
  instantiateMVars m

private structure Slse8Info where
  ctxPrf  : Expr
  rv      : Expr
  env     : Expr
  mem     : Expr
  L       : Expr
  cid     : Expr
  t       : Expr
  tAct    : Expr
  tRb16   : Expr
  tMaxIdx : Expr
  tNs     : Expr
  tSeq    : Expr
  tBmem   : Expr
  tMod32  : Expr
  tAddr0  : Expr
  rb      : Expr
  mx      : Expr
  ns      : Expr
  seq     : Expr
  bMem    : Expr
  maxS    : Expr

private structure Slse8State where
  goal         : MVarId
  baseZeroMemo : Std.HashMap Expr Expr := {}
  defMemo      : Std.HashMap Expr Expr := {}
  nextId       : Nat := 0

private abbrev Slse8M := ReaderT Slse8Info (StateRefT Slse8State TermElabM)

private def noteLocal8 (pfx : String) (prf : Expr) : Slse8M Expr := do
  let st ← get
  let nm := Name.mkSimple s!"_s8_{pfx}_{st.nextId}"
  let (fv, g') ← st.goal.withContext do
    let ty ← inferType prf
    st.goal.note nm prf ty
  set { st with goal := g', nextId := st.nextId + 1 }
  return mkFVar fv

private def parseBase8 (baseE : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let w ← unfoldSymHead8 baseE
  match_expr w with
  | SymTerm.app2 _ b1 b2 =>
    let b1W ← unfoldSymHead8 b1
    let b2W ← unfoldSymHead8 b2
    let (tAct, br) ← match_expr b1W with
      | SymTerm.app2 _ a br => pure (a, br)
      | _ => throwError "slse8_eval_mvi: unexpected base left {b1W}"
    let eqTid ← match_expr b2W with
      | SymTerm.app2 _ et _ => pure et
      | _ => throwError "slse8_eval_mvi: unexpected base right {b2W}"
    let brW ← unfoldSymHead8 br
    let (condE, eqAddr) ← match_expr brW with
      | SymTerm.app2 _ c ea => pure (c, ea)
      | _ => throwError "slse8_eval_mvi: unexpected branch {brW}"
    return (tAct, condE, eqAddr, eqTid)
  | _ => throwError "slse8_eval_mvi: unexpected base {w}"

private partial def guardBaseLeaf8 (gE : Expr) : MetaM Expr := do
  let w ← unfoldSymHead8 gE
  match_expr w with
  | SymTerm.app2 f a _ =>
    let fW ← whnf f
    match_expr fW with
    | Fn2.pbin op =>
      if (← whnf op).isConstOf ``PBin.and then guardBaseLeaf8 a
      else return gE
    | _ => return gE
  | _ => return gE

private structure WriteAddr8Shape where
  chunk   : Nat
  bas4?   : Option Expr
  hasD1   : Bool
  hasD2   : Bool
  coreIsShl : Bool
  tcE     : Expr
  tadjE?  : Option Expr
  tsplitE : Expr
  d1Bas?  : Option Expr
  d2Bas?  : Option Expr

private partial def flattenAdd8 (e : Expr) : MetaM (Array Expr) := do
  let w ← unfoldSymHead8 e
  match_expr w with
  | SymTerm.app2 f a b =>
    let fW ← whnf f
    match_expr fW with
    | Fn2.ibin op _ =>
      if (← whnf op).isConstOf ``IBin.add then
        return (← flattenAdd8 a) ++ (← flattenAdd8 b)
      else return #[e]
    | _ => return #[e]
  | _ => return #[e]

private def classifyD1D2 (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let w ← unfoldSymHead8 e
  match_expr w with
  | SymTerm.app3 _ cmpE tv _ =>
    let tvW ← unfoldSymHead8 tv
    match_expr tvW with
    | SymTerm.const z =>
      let some zv ← slse8IntLit? z | return none
      let cmpW ← unfoldSymHead8 cmpE
      let bas ← match_expr cmpW with
        | SymTerm.app2 f _ _ =>
          let fW ← whnf f
          match_expr fW with
          | Fn2.setp _ ity => pure ((← whnf ity).getAppArgs[0]!)
          | _ => throwError "slse8_eval_mvi: bad setp in d1/d2"
        | _ => throwError "slse8_eval_mvi: bad cmp in d1/d2"
      if zv == 248 then return some (1, bas)
      else if zv == 528 then return some (2, bas)
      else return none
    | _ => return none
  | _ => return none

private def parseCore8 (coreE : Expr) : MetaM (Bool × Expr × Option Expr × Expr) := do
  let w ← unfoldSymHead8 coreE
  match_expr w with
  | SymTerm.app2 _ orE xorR =>
    let orW ← unfoldSymHead8 orE
    let (lhsAnd, rhsAnd) ← match_expr orW with
      | SymTerm.app2 _ l r => pure (l, r)
      | _ => throwError "slse8_eval_mvi: bad core or {orW}"
    let rhsW ← unfoldSymHead8 rhsAnd
    let tcE ← match_expr rhsW with
      | SymTerm.app2 _ tc _ => pure tc
      | _ => throwError "slse8_eval_mvi: bad core tc {rhsW}"
    let xorRW ← unfoldSymHead8 xorR
    let shrE ← match_expr xorRW with
      | SymTerm.app2 _ s _ => pure s
      | _ => throwError "slse8_eval_mvi: bad core xorR {xorRW}"
    let shrW ← unfoldSymHead8 shrE
    let tsplitE ← match_expr shrW with
      | SymTerm.app2 _ sp _ => pure sp
      | _ => throwError "slse8_eval_mvi: bad core tsplit {shrW}"
    let lhsW ← unfoldSymHead8 lhsAnd
    let aE ← match_expr lhsW with
      | SymTerm.app2 _ a _ => pure a
      | _ => throwError "slse8_eval_mvi: bad core lhs {lhsW}"
    let aW ← unfoldSymHead8 aE
    match_expr aW with
    | SymTerm.app2 f _ _ =>
      let fW ← whnf f
      match_expr fW with
      | Fn2.shl _ => return (true, tcE, none, tsplitE)
      | _ => return (false, tcE, some aE, tsplitE)
    | _ => return (false, tcE, some aE, tsplitE)
  | _ => throwError "slse8_eval_mvi: bad core {w}"

private def parseWriteAddr8 (wAddr : Expr) : MetaM WriteAddr8Shape := do
  let w ← unfoldSymHead8 wAddr
  let (bas4?, shlE) ← match_expr w with
    | SymTerm.app2 f a b =>
      let fW ← whnf f
      match_expr fW with
      | Fn2.ibin op ity =>
        if (← whnf op).isConstOf ``IBin.add then
          let bas := (← whnf ity).getAppArgs[0]!
          pure (some bas, a)
        else pure (none, wAddr)
      | _ => pure (none, wAddr)
    | _ => pure (none, wAddr)
  let shlW ← unfoldSymHead8 shlE
  let sumE ← match_expr shlW with
    | SymTerm.app2 _ s _ => pure s
    | _ => throwError "slse8_eval_mvi: expected shl in writeAddr {shlW}"
  let parts ← flattenAdd8 sumE
  let mut hasD1 := false
  let mut hasD2 := false
  let mut d1Bas? : Option Expr := none
  let mut d2Bas? : Option Expr := none
  let mut coreE? : Option Expr := none
  for p in parts do
    if let some (kind, bas) ← classifyD1D2 p then
      if kind == 1 then hasD1 := true; d1Bas? := some bas
      else hasD2 := true; d2Bas? := some bas
    else
      coreE? := some p
  let some coreE := coreE? | throwError "slse8_eval_mvi: missing core in writeAddr {wAddr}"
  let (coreIsShl, tcE, tadjE?, tsplitE) ← parseCore8 coreE
  let c := (if hasD1 then 1 else 0) + (if hasD2 then 2 else 0) + (if bas4?.isSome then 4 else 0)
  return { chunk := c, bas4?, hasD1, hasD2, coreIsShl, tcE, tadjE?, tsplitE, d1Bas?, d2Bas? }

private partial def proveDefRV8 (e : Expr) : Slse8M Expr := do
  if let some p := (← get).defMemo.get? e then return p
  let info ← read
  let g := (← get).goal
  let w ← g.withContext (unfoldSymHead8 e)
  let prf ← match_expr w with
    | SymTerm.const z => g.withContext (mkAppM ``definedRV_const #[info.rv, info.env, info.mem, z])
    | SymTerm.var v =>
      let vW ← g.withContext (whnf v)
      match_expr vW with
      | Var.tid => g.withContext (mkAppM ``definedRV_of_exact #[← mkAppM ``evalIntRV_env_tid #[← mkAppM ``Slse8Ctx.he #[info.ctxPrf], info.mem]])
      | _ => throwError "slse8_eval_mvi: unexpected var in proveDefRV8 {vW}"
    | SymTerm.app1 f a =>
      let pa ← proveDefRV8 a
      let fW ← (← get).goal.withContext (whnf f)
      match_expr fW with
      | Fn1.pnot => (← get).goal.withContext (mkAppM ``definedRV_pnot #[pa])
      | _ => throwError "slse8_eval_mvi: unexpected app1 in proveDefRV8 {fW}"
    | SymTerm.app2 f a b =>
      let fW ← (← get).goal.withContext (whnf f)
      let pa ← proveDefRV8 a
      let pb ← proveDefRV8 b
      match_expr fW with
      | Fn2.ibin op ity =>
        let totTy ← (← get).goal.withContext do
          let mkEqOp (c : Name) := mkEq op (mkConst c)
          let mut acc ← mkEqOp ``IBin.min
          for c in [``IBin.max, ``IBin.xor, ``IBin.or, ``IBin.and, ``IBin.mulHi, ``IBin.mulLo, ``IBin.sub, ``IBin.add] do
            acc ← mkAppM ``Or #[← mkEqOp c, acc]
          pure acc
        let hTot ← (← get).goal.withContext (proveByDecide8 totTy)
        (← get).goal.withContext (mkAppM ``definedRV_ibin_total #[ity, hTot, pa, pb])
      | Fn2.shl ity => (← get).goal.withContext (mkAppM ``definedRV_shl #[ity, pa, pb])
      | Fn2.shr ity => (← get).goal.withContext (mkAppM ``definedRV_shr #[ity, pa, pb])
      | Fn2.setp c ity => (← get).goal.withContext (mkAppM ``definedRV_setp #[c, ity, pa, pb])
      | Fn2.pbin op => (← get).goal.withContext (mkAppM ``definedRV_pbin #[op, pa, pb])
      | _ => throwError "slse8_eval_mvi: unexpected app2 in proveDefRV8 {fW}"
    | SymTerm.app3 f c a b =>
      let fW ← (← get).goal.withContext (whnf f)
      match_expr fW with
      | Fn3.selp =>
        let pc ← proveDefRV8 c
        let pa ← proveDefRV8 a
        let pb ← proveDefRV8 b
        (← get).goal.withContext (mkAppM ``definedRV_selp #[pc, pa, pb])
      | _ => throwError "slse8_eval_mvi: unexpected app3 in proveDefRV8 {fW}"
    | _ => throwError "slse8_eval_mvi: unexpected expr in proveDefRV8 {w}"
  let prfN ← noteLocal8 "def" prf
  modify fun s => { s with defMemo := s.defMemo.insert e prfN }
  return prfN

private def findXInSwiz8Inv (tcE : Expr) : MetaM Expr := do
  let w ← unfoldSymHead8 tcE
  let mut cur := w
  for _ in [0:7] do
    match_expr cur with
    | SymTerm.app2 _ l _ => cur ← unfoldSymHead8 l
    | _ => throwError "slse8_eval_mvi: bad swiz8Inv spine"
  let shlArg ← match_expr cur with | SymTerm.app2 _ a _ => unfoldSymHead8 a | _ => throwError "slse8_eval_mvi: bad shl0"
  let xorL ← match_expr shlArg with | SymTerm.app2 _ a _ => unfoldSymHead8 a | _ => throwError "slse8_eval_mvi: bad xor0"
  let andL ← match_expr xorL with | SymTerm.app2 _ a _ => unfoldSymHead8 a | _ => throwError "slse8_eval_mvi: bad and0"
  match_expr andL with | SymTerm.app2 _ x _ => return x | _ => throwError "slse8_eval_mvi: bad shr0"

private partial def proveSumEval8 (tcNat : Expr) (htcLt : Expr) (htcE hadjE hspE : Expr)
    (e : Expr) : Slse8M (Expr × Expr) := do
  let g := (← get).goal
  let w ← g.withContext (unfoldSymHead8 e)
  match_expr w with
  | SymTerm.app2 f a b =>
    let fW ← g.withContext (whnf f)
    match_expr fW with
    | Fn2.ibin op _ =>
      if (← g.withContext (whnf op)).isConstOf ``IBin.add then
        let (va, pa) ← proveSumEval8 tcNat htcLt htcE hadjE hspE a
        let (vb, pb) ← proveSumEval8 tcNat htcLt htcE hadjE hspE b
        let vsum ← g.withContext (mkAppM ``HAdd.hAdd #[va, vb])
        let hlt ← g.withContext do
          let m ← mkFreshExprMVar (← mkAppM ``LT.lt #[vsum, mkNatLit (2 ^ 31)]) .syntheticOpaque
          let htcLtStx ← Term.exprToSyntax htcLt
          let _ ← Elab.runTactic m.mvarId! (← `(tactic| (have := swiz8OfTc_lt_256 _ $htcLtStx; dsimp only [swiz8D1, swiz8D2]; split_ifs <;> omega)))
          instantiateMVars m
        let p ← g.withContext (mkAppM ``evalIntRV_sum_comm_nat #[pa, pb, ← mkEqRefl vsum, hlt])
        return (vsum, p)
      else
        let p ← g.withContext (mkAppM ``evalIntRV_swiz8_core_adj #[htcE, hadjE, hspE, htcLt])
        let ok ← g.withContext do
          let ty ← inferType p
          let lhs := ty.getAppArgs[1]!.getAppArgs.back!
          isDefEq lhs e
        if ok then
          return (← g.withContext (mkAppM ``swiz8OfTc #[tcNat]), p)
        else
          let p2 ← g.withContext (mkAppM ``evalIntRV_swiz8_core_shl #[htcE, hspE, htcLt])
          return (← g.withContext (mkAppM ``swiz8OfTc #[tcNat]), p2)
    | _ => throwError "slse8_eval_mvi: unexpected sum term {w}"
  | SymTerm.app3 _ cmpE tv _ =>
    let some (kind, bas) ← g.withContext (classifyD1D2 e)
      | throwError "slse8_eval_mvi: unexpected selp in sum {w}"
    if kind == 1 then
      let p ← g.withContext do
        mkAppOptM ``evalIntRV_swiz8_d1
          #[none, none, none, none, none, none, none, none, none, some bas, none, some tcNat, some hspE, some htcLt]
      return (← g.withContext (mkAppM ``swiz8D1 #[tcNat]), p)
    else
      let p ← g.withContext do
        mkAppOptM ``evalIntRV_swiz8_d2
          #[none, none, none, none, none, none, none, none, none, some bas, none, some tcNat, some hspE, some htcLt]
      return (← g.withContext (mkAppM ``swiz8D2 #[tcNat]), p)
  | _ => throwError "slse8_eval_mvi: unexpected sum leaf {w}"

private def proveWriteAddrEval8 (sh : WriteAddr8Shape) (tcNat htcLt htcE hadjE hspE : Expr)
    (wAddr : Expr) : Slse8M Expr := do
  let g := (← get).goal
  let w ← g.withContext (unfoldSymHead8 wAddr)
  let shlE ← match sh.bas4? with
    | some _ => g.withContext do
      match_expr w with | SymTerm.app2 _ a _ => pure a | _ => throwError "slse8_eval_mvi: bad +4096"
    | none => pure wAddr
  let sumE ← g.withContext do
    let sw ← unfoldSymHead8 shlE
    match_expr sw with | SymTerm.app2 _ s _ => pure s | _ => throwError "slse8_eval_mvi: bad shl"
  let (vsum, psum) ← proveSumEval8 tcNat htcLt htcE hadjE hspE sumE
  let cLow := sh.chunk % 4
  let hsumEq ← g.withContext do
    let d1E ← if sh.hasD1 then mkAppM ``swiz8D1 #[tcNat] else pure (mkNatLit 0)
    let d2E ← if sh.hasD2 then mkAppM ``swiz8D2 #[tcNat] else pure (mkNatLit 0)
    let tgtSum ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[← mkAppM ``swiz8OfTc #[tcNat], d1E], d2E]
    let m ← mkFreshExprMVar (← mkEq vsum tgtSum) .syntheticOpaque
    let _ ← Elab.runTactic m.mvarId! (← `(tactic| omega))
    instantiateMVars m
  let psum' ← g.withContext do
    let hcast ← mkCongrArg (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none]) hsumEq
    let hsome ← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) hcast
    mkEqTrans psum hsome
  let hcLow ← g.withContext (proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit cLow, mkNatLit 4]))
  let pshl ← g.withContext do
    mkAppOptM ``evalIntRV_swiz8_write_addr_eq
      #[none, none, none, none, none, none, none, none, none, some sumE, some tcNat, some (mkNatLit cLow),
        some psum', some htcLt, some hcLow]
  match sh.bas4? with
  | none => return pshl
  | some bas4 =>
    g.withContext do
      mkAppOptM ``evalIntRV_swiz8_write_addr_add4096
        #[none, none, none, none, none, none, none, none, none, some bas4, some shlE, some tcNat,
          some (mkNatLit cLow), some pshl, some htcLt, some hcLow]

private def proveBaseZeroDisjoint8 (ck : Nat) (haddrK hdefAddrK : Expr) (baseE : Expr) : Slse8M Expr := do
  if let some p := (← get).baseZeroMemo.get? baseE then return p
  let info ← read
  let g := (← get).goal
  let (tActE, condE, eqAddrE, eqTidE) ← g.withContext (parseBase8 baseE)
  let eqW ← g.withContext (unfoldSymHead8 eqAddrE)
  let wAddr ← g.withContext do
    match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "slse8_eval_mvi: bad eqAddr"
  let sh ← g.withContext (parseWriteAddr8 wAddr)
  let xE ← g.withContext (findXInSwiz8Inv sh.tcE)
  let rAddrKey ← g.withContext do
    let ew ← unfoldSymHead8 eqAddrE
    match_expr ew with | SymTerm.app2 _ _ ra => pure ra | _ => pure eqAddrE
  modify fun s => { s with defMemo := s.defMemo.insert rAddrKey hdefAddrK }
  let xW ← (← get).goal.withContext (unfoldSymHead8 xE)
  let hxU32 ← match_expr xW with
    | SymTerm.app2 f a b =>
      let pa ← proveDefRV8 a
      let pb ← proveDefRV8 b
      let fW ← (← get).goal.withContext (whnf f)
      match_expr fW with
      | Fn2.shr _ => (← get).goal.withContext (mkAppM ``definedU32RV_shr #[pa, pb])
      | Fn2.ibin _ _ => (← get).goal.withContext (mkAppM ``definedU32RV_xor #[pa, pb])
      | _ => throwError "slse8_eval_mvi: unexpected xE head {fW}"
    | _ => throwError "slse8_eval_mvi: unexpected xE {xW}"
  let pDisj ← do
    let m ← (← get).goal.withContext do
      let mGoal ← mkEq (← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, baseE]) (← mkAppM ``Option.some #[toExpr (0 : ℤ)])
      mkFreshExprMVar mGoal .syntheticOpaque
    let (fv, gSub) ← m.mvarId!.note `hxU32 hxU32
    let sgs ← gSub.cases fv
    let some s0 := sgs[0]? | throwError "slse8_eval_mvi: cases on hxU32 in subgoal failed"
    let gS := s0.mvarId
    let hvAll := s0.fields[1]!
    let savedSt ← get
    set { savedSt with goal := gS }
    let hvF ← (← get).goal.withContext (mkAppM ``And.left #[hvAll])
    let hvRest ← (← get).goal.withContext (mkAppM ``And.right #[hvAll])
    let hv0 ← (← get).goal.withContext (mkAppM ``And.left #[hvRest])
    let hv32 ← (← get).goal.withContext (mkAppM ``And.right #[hvRest])
    let htcRaw ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8Inv_any #[hvF, hv0, hv32])
    let htcN ← noteLocal8 "tc" htcRaw
    let tcNat ← (← get).goal.withContext do
      let ty ← inferType htcN
      let someV := ty.getAppArgs[2]!
      let intV := someV.getAppArgs[1]!
      pure intV.getAppArgs.back!
    let htcLt ← (← get).goal.withContext do
      let argN := tcNat.getAppArgs.back!
      mkAppM ``swiz8Inv_lt_256 #[argN]
    let hadj ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_adj_lt256 #[htcN, htcLt])
    let hadjN ← noteLocal8 "adj" hadj
    let hsp ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_split_local0 #[hadjN, htcLt])
    let hspN ← noteLocal8 "sp" hsp
    let hwAddr ← proveWriteAddrEval8 sh tcNat htcLt htcN hadjN hspN wAddr
    let heq0 ← (← get).goal.withContext do
      let hcj ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit sh.chunk, mkNatLit 8])
      let hck ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit ck, mkNatLit 8])
      let hne ← proveByDecide8 (← mkAppM ``Ne #[mkNatLit sh.chunk, mkNatLit ck])
      mkAppM ``evalIntRV_swiz8_eq_zero_of_ne #[hwAddr, haddrK, htcLt, ← mkAppM ``Slse8Ctx.ht_lt #[info.ctxPrf], hcj, hck, hne]
    let hbase0 ← (← get).goal.withContext (mkAppM ``evalIntRV_sLSE_base_zero #[tActE, condE, eqTidE, heq0])
    (← get).goal.assign hbase0
    set savedSt
    instantiateMVars m
  let pN ← noteLocal8 "bz" pDisj
  modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE pN }
  return pN

private partial def proveGuardZero8 (ck : Nat) (haddrK hdefAddrK : Expr) (gE : Expr) : Slse8M Expr := do
  let w ← (← get).goal.withContext (unfoldSymHead8 gE)
  match_expr w with
  | SymTerm.app2 f a b =>
    let isAnd ← (← get).goal.withContext do
      let fW ← whnf f
      match_expr fW with
      | Fn2.pbin op => return (← whnf op).isConstOf ``PBin.and
      | _ => return false
    if isAnd then
      let ha0 ← proveGuardZero8 ck haddrK hdefAddrK a
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_left0_ex #[b, ha0])
    else
      proveBaseZeroDisjoint8 ck haddrK hdefAddrK gE
  | _ => proveBaseZeroDisjoint8 ck haddrK hdefAddrK gE

private partial def proveDisjOne8 (ck : Nat) (haddrK hdefAddrK : Expr) (e : Expr) : Slse8M Expr := do
  let w ← (← get).goal.withContext (unfoldSymHead8 e)
  match_expr w with
  | SymTerm.app2 f a b =>
    let opKind ← (← get).goal.withContext do
      let fW ← whnf f
      match_expr fW with
      | Fn2.pbin op =>
        let opW ← whnf op
        if opW.isConstOf ``PBin.and then return 1
        else if opW.isConstOf ``PBin.or then return 2
        else return 0
      | _ => return 0
    if opKind == 1 then
      let pa ← proveDisjOne8 ck haddrK hdefAddrK a
      let pb ← proveDisjOne8 ck haddrK hdefAddrK b
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_ones #[pa, pb])
    else if opKind == 2 then
      let aW ← (← get).goal.withContext (unfoldSymHead8 a)
      match_expr aW with
      | SymTerm.app1 _ baseE =>
        let hb0 ← proveBaseZeroDisjoint8 ck haddrK hdefAddrK baseE
        (← get).goal.withContext do
          let hnot1 ← mkAppM ``evalIntRV_pnot_zero #[hb0]
          mkAppM ``evalIntRV_pbin_or_left_ex #[b, hnot1]
      | _ => throwError "slse8_eval_mvi: expected pnot in disj {aW}"
    else throwError "slse8_eval_mvi: unexpected app2 in disj {w}"
  | SymTerm.app1 _ baseE =>
    let hb0 ← proveBaseZeroDisjoint8 ck haddrK hdefAddrK baseE
    (← get).goal.withContext (mkAppM ``evalIntRV_pnot_zero #[hb0])
  | _ => throwError "slse8_eval_mvi: unexpected disj {w}"

private partial def proveGuardOne8 (ck : Nat) (haddrK hdefAddrK hBase1 : Expr) (gE : Expr) : Slse8M Expr := do
  let w ← (← get).goal.withContext (unfoldSymHead8 gE)
  match_expr w with
  | SymTerm.app2 f a rest =>
    let isAnd ← (← get).goal.withContext do
      let fW ← whnf f
      match_expr fW with
      | Fn2.pbin op => return (← whnf op).isConstOf ``PBin.and
      | _ => return false
    if isAnd then
      let ha ← proveGuardOne8 ck haddrK hdefAddrK hBase1 a
      let hrest ← proveDisjOne8 ck haddrK hdefAddrK rest
      (← get).goal.withContext (mkAppM ``evalIntRV_pbin_and_ones #[ha, hrest])
    else return hBase1
  | _ => return hBase1

private def evalMatchingBase8 (ck k32 : Nat) (haddrK : Expr) (baseE : Expr) (isLtBranch : Bool) (hCmp : Expr) :
    Slse8M (Bool × Expr × Expr × Expr) := do
  let info ← read
  let g := (← get).goal
  let (tActE, condE, eqAddrE, eqTidE) ← g.withContext (parseBase8 baseE)
  let eqW ← g.withContext (unfoldSymHead8 eqAddrE)
  let wAddr ← g.withContext do
    match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "slse8_eval_mvi: bad eqAddr in match"
  let sh ← g.withContext (parseWriteAddr8 wAddr)
  let condW ← g.withContext (unfoldSymHead8 condE)
  let (rsE, tcLtE) ← g.withContext do
    match_expr condW with | SymTerm.app2 _ rs tl => pure (rs, tl) | _ => throwError "slse8_eval_mvi: bad cond"
  let rsW ← g.withContext (unfoldSymHead8 rsE)
  let (rowOkE, spGuardE) ← g.withContext do
    match_expr rsW with | SymTerm.app2 _ ro sg => pure (ro, sg) | _ => throwError "slse8_eval_mvi: bad rs"
  let spW ← g.withContext (unfoldSymHead8 spGuardE)
  let isLoad ← g.withContext do
    match_expr spW with | SymTerm.app1 _ _ => return false | _ => return true
  let xE ← g.withContext (findXInSwiz8Inv sh.tcE)
  let htc ← g.withContext do
    let xW ← unfoldSymHead8 xE
    let (hasXor, shrE) ← match_expr xW with
      | SymTerm.app2 f a _ =>
        let fW ← whnf f
        match_expr fW with
        | Fn2.ibin op _ => if (← whnf op).isConstOf ``IBin.xor then pure (true, a) else pure (false, xE)
        | _ => pure (false, xE)
      | _ => pure (false, xE)
    let shrW ← unfoldSymHead8 shrE
    let subOrAddr ← match_expr shrW with | SymTerm.app2 _ a _ => pure a | _ => throwError "slse8_eval_mvi: bad shr in xE"
    let saW ← unfoldSymHead8 subOrAddr
    let subBas? ← match_expr saW with
      | SymTerm.app2 f _ _ =>
        let fW ← whnf f
        match_expr fW with
        | Fn2.ibin op ity =>
          if (← whnf op).isConstOf ``IBin.sub then pure (some ((← whnf ity).getAppArgs[0]!)) else pure none
        | _ => pure none
      | _ => pure none
    let hck ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit ck, mkNatLit 8])
    let htLt ← mkAppM ``Slse8Ctx.ht_lt #[info.ctxPrf]
    match subBas? with
    | none =>
      let hsh ← mkAppM ``evalIntRV_swiz8_shr_direct #[haddrK, htLt, hck]
      if hasXor then
        let xr := swiz8ChunkXor ck
        let hvLt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
          ← mkAppM ``HShiftRight.hShiftRight #[← mkAppM ``swiz8ChunkAddr #[info.t, mkNatLit ck], mkNatLit 2],
          mkNatLit (2 ^ 32)]) .syntheticOpaque
        let ctxStx ← Term.exprToSyntax info.ctxPrf
        let ckStx := Syntax.mkNumLit (toString ck)
        let _ ← Elab.runTactic hvLt.mvarId! (← `(tactic| (have := swiz8ChunkAddr_range _ (Slse8Ctx.ht_lt $ctxStx) $ckStx (by decide); rw [Nat.shiftRight_eq_div_pow]; omega)))
        let hxrLt ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit xr, mkNatLit (2 ^ 32)])
        let hx ← mkAppM ``evalIntRV_swiz8_shr_xor #[hsh, ← instantiateMVars hvLt, hxrLt]
        mkAppOptM ``evalIntRV_swiz8Inv_match_direct
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hx, some htLt, some hck]
      else
        let hxr0 ← proveByDecide8 (← mkEq (← mkAppM ``swiz8ChunkXor #[mkNatLit ck]) (mkNatLit 0))
        mkAppOptM ``evalIntRV_swiz8Inv_match_direct_noxor
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hsh, some hxr0, some htLt, some hck]
    | some basSub =>
      let hck4 ← proveByDecide8 (← mkAppM ``LE.le #[mkNatLit 4, mkNatLit ck])
      let hsh ← mkAppOptM ``evalIntRV_swiz8_shr_sub4096
        #[none, none, none, none, none, none, none, none, none, some basSub, none, some info.t, some (mkNatLit ck),
          some haddrK, some htLt, some hck4, some hck]
      if hasXor then
        let xr := swiz8ChunkXor ck
        let hvLt ← mkFreshExprMVar (← mkAppM ``LT.lt #[
          ← mkAppM ``HShiftRight.hShiftRight #[
            ← mkAppM ``HSub.hSub #[← mkAppM ``swiz8ChunkAddr #[info.t, mkNatLit ck], mkNatLit 4096], mkNatLit 2],
          mkNatLit (2 ^ 32)]) .syntheticOpaque
        let ctxStx ← Term.exprToSyntax info.ctxPrf
        let ckStx := Syntax.mkNumLit (toString ck)
        let _ ← Elab.runTactic hvLt.mvarId! (← `(tactic| (have := swiz8ChunkAddr_range _ (Slse8Ctx.ht_lt $ctxStx) $ckStx (by decide); rw [Nat.shiftRight_eq_div_pow]; omega)))
        let hxrLt ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit xr, mkNatLit (2 ^ 32)])
        let hx ← mkAppM ``evalIntRV_swiz8_shr_xor #[hsh, ← instantiateMVars hvLt, hxrLt]
        mkAppOptM ``evalIntRV_swiz8Inv_match_sub4096
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hx, some htLt, some hck4, some hck]
      else
        let hxr0 ← proveByDecide8 (← mkEq (← mkAppM ``swiz8ChunkXor #[mkNatLit ck]) (mkNatLit 0))
        mkAppOptM ``evalIntRV_swiz8Inv_match_sub4096_noxor
          #[none, none, none, none, none, none, none, none, none, some xE, some info.t, some (mkNatLit ck), some hsh, some hxr0, some htLt, some hck4, some hck]
  let htcN ← noteLocal8 "tc" htc
  let tcNat ← (← get).goal.withContext do
    mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit 8],
      ← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 32]]
  let htwLt ← (← get).goal.withContext do
    let m ← mkFreshExprMVar (← mkAppM ``LT.lt #[tcNat, mkNatLit 256]) .syntheticOpaque
    let _ ← Elab.runTactic m.mvarId! (← `(tactic| (have := Slse8Ctx.ht_lt $(← Term.exprToSyntax info.ctxPrf); omega)))
    instantiateMVars m
  let hadj ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_adj_lt256 #[htcN, htwLt])
  let hadjN ← noteLocal8 "adj" hadj
  let hrowLocRaw ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_row_local #[htcN, hadjN, htwLt])
  let hrowLoc ← (← get).goal.withContext do
    let heq ← mkFreshExprMVar (← mkEq (← mkAppM ``HMod.hMod #[tcNat, mkNatLit 8]) (← mkAppM ``HDiv.hDiv #[info.t, mkNatLit 32])) .syntheticOpaque
    let _ ← Elab.runTactic heq.mvarId! (← `(tactic| (have := Slse8Ctx.ht_lt $(← Term.exprToSyntax info.ctxPrf); omega)))
    let hcast ← mkCongrArg (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none]) (← instantiateMVars heq)
    let hsome ← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) hcast
    mkEqTrans hrowLocRaw hsome
  let hrowLocN ← noteLocal8 "rl" hrowLoc
  let hsp0Raw ← (← get).goal.withContext (mkAppM ``evalIntRV_swiz8_split_local0 #[hadjN, htwLt])
  let hsp0N ← noteLocal8 "sp0" hsp0Raw
  let hsplitLocRaw ← (← get).goal.withContext do
    if k32 == 0 then pure hsp0N
    else
      let hk ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit k32, mkNatLit (2 ^ 30)])
      mkAppM ``evalIntRV_swiz8_split_local_off #[hadjN, htwLt, hk]
  let sNat ← (← get).goal.withContext do
    if k32 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 32]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit k32]
  let hsplitLoc ← (← get).goal.withContext do
    let lhsNat ← if k32 == 0 then mkAppM ``HDiv.hDiv #[tcNat, mkNatLit 8]
      else mkAppM ``HAdd.hAdd #[← mkAppM ``HDiv.hDiv #[tcNat, mkNatLit 8], mkNatLit k32]
    let heq ← mkFreshExprMVar (← mkEq lhsNat sNat) .syntheticOpaque
    let _ ← Elab.runTactic heq.mvarId! (← `(tactic| (have := Slse8Ctx.ht_lt $(← Term.exprToSyntax info.ctxPrf); omega)))
    let hcast ← mkCongrArg (← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none]) (← instantiateMVars heq)
    let hsome ← mkCongrArg (mkConst ``Option.some [Level.zero] |>.app (mkConst ``Int)) hcast
    mkEqTrans hsplitLocRaw hsome
  let hsplitLocN ← noteLocal8 "sl" hsplitLoc
  let sInt ← (← get).goal.withContext (mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat])
  let hspLt ← (← get).goal.withContext do
    let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sInt]) .syntheticOpaque
    let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
    let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sInt, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
    let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
    if isLtBranch then
      mkAppM ``evalIntRV_sLSE_split_lt_true #[hsplitLocN, ← mkAppM ``Slse8Ctx.hns #[info.ctxPrf],
        ← instantiateMVars hs0, ← instantiateMVars hsl,
        ← mkAppM ``Slse8Ctx.hns0 #[info.ctxPrf], ← mkAppM ``Slse8Ctx.hns_lt #[info.ctxPrf], hCmp]
    else
      mkAppM ``evalIntRV_sLSE_split_lt_false #[hsplitLocN, ← mkAppM ``Slse8Ctx.hns #[info.ctxPrf],
        ← instantiateMVars hs0, ← instantiateMVars hsl,
        ← mkAppM ``Slse8Ctx.hns0 #[info.ctxPrf], ← mkAppM ``Slse8Ctx.hns_lt #[info.ctxPrf], hCmp]
  let hspGuard ← (← get).goal.withContext do
    if isLoad then pure hspLt
    else if isLtBranch then mkAppM ``evalIntRV_pnot_one #[hspLt]
    else mkAppM ``evalIntRV_pnot_zero #[hspLt]
  let active := isLoad == isLtBranch
  let hBase ← if active then do
      let hwAddr ← proveWriteAddrEval8 sh tcNat htwLt htcN hadjN hsp0N wAddr
      (← get).goal.withContext do
        let hrowOk ← mkAppM ``evalIntRV_swiz8_row_ok #[
          ← mkAppM ``Slse8Ctx.hact #[info.ctxPrf], ← mkAppM ``Slse8Ctx.hrb16 #[info.ctxPrf],
          hrowLocN, ← mkAppM ``Slse8Ctx.hmx #[info.ctxPrf],
          ← mkAppM ``Slse8Ctx.hrow0 #[info.ctxPrf], ← mkAppM ``Slse8Ctx.hrow_lt #[info.ctxPrf],
          ← mkAppM ``Slse8Ctx.hmx_lt #[info.ctxPrf]]
        let htcLt ← mkAppM ``evalIntRV_sLSE_tc_lt256 #[htcN, htwLt]
        let hcond1 ← mkAppM ``evalIntRV_pbin_and_ones #[← mkAppM ``evalIntRV_pbin_and_ones #[hrowOk, hspGuard], htcLt]
        let hck ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit ck, mkNatLit 8])
        let heq1 ← mkAppM ``evalIntRV_swiz8_eq_one_match #[hwAddr, haddrK, ← mkAppM ``Slse8Ctx.ht_lt #[info.ctxPrf], hck]
        mkAppM ``evalIntRV_sLSE_base_match_one #[eqTidE, ← mkAppM ``Slse8Ctx.hact #[info.ctxPrf], hcond1, heq1]
    else
      (← get).goal.withContext do
        let hcond0 ← mkAppM ``evalIntRV_pbin_and_left0_ex #[tcLtE,
          ← mkAppM ``evalIntRV_pbin_and_right0_ex #[rowOkE, hspGuard]]
        mkAppM ``evalIntRV_sLSE_base_match_zero #[tActE, eqAddrE, eqTidE, hcond0]
  let hBaseN ← noteLocal8 (if isLoad then "mL" else "mF") hBase
  return (isLoad, hBaseN, hrowLocN, hsplitLocN)

private partial def findCompanionBase8 (ck : Nat) (e : Expr) : MetaM (Option Expr) := do
  let w ← unfoldSymHead8 e
  match_expr w with
  | SymTerm.app3 _ g' _ r' =>
    let b' ← guardBaseLeaf8 g'
    let (_, _, eq', _) ← parseBase8 b'
    let eqW' ← unfoldSymHead8 eq'
    let wa' ← match_expr eqW' with | SymTerm.app2 _ wa _ => pure wa | _ => return none
    let sh ← parseWriteAddr8 wa'
    if sh.chunk == ck then return some b' else findCompanionBase8 ck r'
  | _ => return none

private partial def proveSelpReadNum8 (ck k32 : Nat) (haddrK hdefAddrK hLt xF hxF hBounds : Expr)
    (selpE : Expr) : Slse8M Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSymHead8 selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf8 gE)
    let (_, _, eqAddrE, _) ← (← get).goal.withContext (parseBase8 baseE)
    let eqW ← (← get).goal.withContext (unfoldSymHead8 eqAddrE)
    let wAddr ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "slse8_eval_mvi: bad eqAddr"
    let sh ← (← get).goal.withContext (parseWriteAddr8 wAddr)
    if sh.chunk ≠ ck then
      let hg0 ← proveGuardZero8 ck haddrK hdefAddrK gE
      let hrest ← proveSelpReadNum8 ck k32 haddrK hdefAddrK hLt xF hxF hBounds restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isLoad, hBase, hRowLoc, hSplitLoc) ← evalMatchingBase8 ck k32 haddrK baseE true hLt
      if !isLoad then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero8 ck haddrK hdefAddrK gE
        let hrest ← proveSelpReadNum8 ck k32 haddrK hdefAddrK hLt xF hxF hBounds restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        if let some compBase ← (← get).goal.withContext (findCompanionBase8 ck restE) then
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase8 ck k32 haddrK compBase true hLt
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne8 ck haddrK hdefAddrK hBase gE
        (← get).goal.withContext do
          let hrowLt31 ← mkAppM ``lt_trans #[← mkAppM ``Slse8Ctx.hrow_lt #[info.ctxPrf],
            ← mkAppM ``Slse8Ctx.hmx_lt #[info.ctxPrf]]
          let sNat ← if k32 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 32]
            else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit k32]
          let sInt ← mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat]
          let hs0 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (0 : ℤ), sInt]) .syntheticOpaque
          let _ ← Elab.runTactic hs0.mvarId! (← `(tactic| omega))
          let hsl ← mkFreshExprMVar (← mkAppM ``LT.lt #[sInt, toExpr ((2 : ℤ) ^ 31)]) .syntheticOpaque
          let _ ← Elab.runTactic hsl.mvarId! (← `(tactic| omega))
          let isBshi ← do
            let vW ← unfoldSymHead8 vE
            match_expr vW with
            | SymTerm.app1 _ addrE =>
              let aW ← unfoldSymHead8 addrE
              match_expr aW with
              | SymTerm.app2 _ _ shlE =>
                let shW ← unfoldSymHead8 shlE
                match_expr shW with
                | SymTerm.app2 _ sumE _ =>
                  let suW ← unfoldSymHead8 sumE
                  match_expr suW with
                  | SymTerm.app2 _ _ lastE =>
                    let lW ← unfoldSymHead8 lastE
                    match_expr lW with
                    | SymTerm.app1 _ _ => pure true
                    | _ => pure false
                  | _ => pure true
                | _ => pure true
              | _ => pure true
            | _ => pure true
          let addrLemma := if isBshi then ``evalIntRV_lse_accum_addr_bshi8 else ``evalIntRV_lse_accum_addr_hbis8
          let hAddr ← mkAppM addrLemma #[
            ← mkAppM ``Slse8Ctx.he #[info.ctxPrf],
            ← mkAppM ``Slse8Ctx.hp72 #[info.ctxPrf],
            ← mkAppM ``Slse8Ctx.hp96 #[info.ctxPrf],
            ← mkAppM ``Slse8Ctx.hp104 #[info.ctxPrf],
            ← mkAppM ``Slse8Ctx.hp112 #[info.ctxPrf],
            ← mkAppM ``Slse8Ctx.hrb16 #[info.ctxPrf],
            hRowLoc,
            ← mkAppM ``Slse8Ctx.hseq #[info.ctxPrf],
            ← mkAppM ``Slse8Ctx.hbmem #[info.ctxPrf],
            hSplitLoc,
            ← mkAppM ``Slse8Ctx.hrow0 #[info.ctxPrf],
            hrowLt31,
            ← mkAppM ``Slse8Ctx.hseq_pos #[info.ctxPrf],
            ← instantiateMVars hs0, ← instantiateMVars hsl]
          let hInit ← mkAppM ``evalRunVal_initCell_fp32 #[hAddr, hBounds, hxF]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hInit]
  | _ => throwError "slse8_eval_mvi: end of selp chain in proveSelpReadNum8"

private partial def proveSelpReadNegInf8 (ck k32 : Nat) (haddrK hdefAddrK hGe : Expr)
    (selpE : Expr) : Slse8M Expr := do
  let info ← read
  let sW ← (← get).goal.withContext (unfoldSymHead8 selpE)
  match_expr sW with
  | SymTerm.app3 _ gE vE restE =>
    let baseE ← (← get).goal.withContext (guardBaseLeaf8 gE)
    let (_, _, eqAddrE, _) ← (← get).goal.withContext (parseBase8 baseE)
    let eqW ← (← get).goal.withContext (unfoldSymHead8 eqAddrE)
    let wAddr ← (← get).goal.withContext do
      match_expr eqW with | SymTerm.app2 _ wa _ => pure wa | _ => throwError "slse8_eval_mvi: bad eqAddr"
    let sh ← (← get).goal.withContext (parseWriteAddr8 wAddr)
    if sh.chunk ≠ ck then
      let hg0 ← proveGuardZero8 ck haddrK hdefAddrK gE
      let hrest ← proveSelpReadNegInf8 ck k32 haddrK hdefAddrK hGe restE
      (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
    else
      let (isLoad, hBase, _, _) ← evalMatchingBase8 ck k32 haddrK baseE false hGe
      if isLoad then
        modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert baseE hBase }
        let hg0 ← proveGuardZero8 ck haddrK hdefAddrK gE
        let hrest ← proveSelpReadNegInf8 ck k32 haddrK hdefAddrK hGe restE
        (← get).goal.withContext (mkAppM ``evalRunVal_selp_skip #[vE, hg0, hrest])
      else
        if let some compBase ← (← get).goal.withContext (findCompanionBase8 ck restE) then
          if !(← get).baseZeroMemo.contains compBase then
            let (_, hComp0, _, _) ← evalMatchingBase8 ck k32 haddrK compBase false hGe
            modify fun s => { s with baseZeroMemo := s.baseZeroMemo.insert compBase hComp0 }
        let hg1 ← proveGuardOne8 ck haddrK hdefAddrK hBase gE
        (← get).goal.withContext do
          let hConst ← mkAppM ``evalRunVal_const #[info.rv, info.env, info.mem, toExpr (4286578688 : ℤ)]
          mkAppM ``evalRunVal_selp_take #[restE, hg1, hConst]
  | _ => throwError "slse8_eval_mvi: end of selp chain in proveSelpReadNegInf8"

private partial def findInitSharedAddr8 (e : Expr) : MetaM Expr := do
  let w ← unfoldSymHead8 e
  match_expr w with
  | SymTerm.app3 _ _ _ rest => findInitSharedAddr8 rest
  | SymTerm.app1 _ addr => return addr
  | _ => throwError "slse8_eval_mvi: expected initShared at tail of selp chain, got {w}"

private partial def proveReadAddr8 (addrE : Expr) : Slse8M (Nat × Expr) := do
  let info ← read
  let g := (← get).goal
  if addrE == info.tAddr0 then
    return (0, ← g.withContext (mkAppM ``Slse8Ctx.haddr0 #[info.ctxPrf]))
  let w ← g.withContext (unfoldSymHead8 addrE)
  match_expr w with
  | SymTerm.app2 f lhs rhs =>
    let fW ← g.withContext (whnf f)
    match_expr fW with
    | Fn2.ibin op ity =>
      if (← g.withContext (whnf op)).isConstOf ``IBin.add then
        let bas := (← g.withContext (whnf ity)).getAppArgs[0]!
        let (cL, pL) ← proveReadAddr8 lhs
        let rhsW ← g.withContext (unfoldSymHead8 rhs)
        match_expr rhsW with
        | SymTerm.const z =>
          let some zv ← g.withContext (slse8IntLit? z) | throwError "slse8_eval_mvi: non-lit read off"
          if zv == 4096 then
            let hcL ← g.withContext (proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit cL, mkNatLit 4]))
            let p ← g.withContext do
              mkAppOptM ``evalIntRV_swiz8_chunk_add_4096
                #[none, none, none, none, none, none, none, none, none, some bas, some lhs,
                  some info.t, some (mkNatLit cL), some pL, some (← mkAppM ``Slse8Ctx.ht_lt #[info.ctxPrf]), some hcL]
            return (cL + 4, p)
          else throwError "slse8_eval_mvi: unexpected const {zv} in readAddr"
        | SymTerm.app3 _ cmpE tv _ =>
          let tvW ← g.withContext (unfoldSymHead8 tv)
          let some zv ← (match_expr tvW with | SymTerm.const z => g.withContext (slse8IntLit? z) | _ => pure none)
            | throwError "slse8_eval_mvi: bad read selp const"
          let basCmp ← g.withContext do
            let cmpW ← unfoldSymHead8 cmpE
            match_expr cmpW with
            | SymTerm.app2 f' _ _ =>
              let fW' ← whnf f'
              match_expr fW' with
              | Fn2.setp _ ity' => pure ((← whnf ity').getAppArgs[0]!)
              | _ => throwError "slse8_eval_mvi: bad read setp"
            | _ => throwError "slse8_eval_mvi: bad read cmp"
          if zv == 992 then
            let hcL ← g.withContext (proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit cL, mkNatLit 4]))
            let hev ← g.withContext (proveByDecide8 (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit cL, mkNatLit 2]) (mkNatLit 0)))
            let p ← g.withContext do
              mkAppOptM ``evalIntRV_swiz8_chunk_add_d1
                #[none, none, none, none, none, none, none, none, none, some bas, some basCmp,
                  some lhs, some info.tMod32, some info.t, some (mkNatLit cL), some pL,
                  some (← mkAppM ``Slse8Ctx.hmod32 #[info.ctxPrf]),
                  some (← mkAppM ``Slse8Ctx.ht_lt #[info.ctxPrf]), some hcL, some hev]
            return (cL + 1, p)
          else if zv == 2112 then
            let hcL ← g.withContext (proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit cL, mkNatLit 2]))
            let p ← g.withContext do
              mkAppOptM ``evalIntRV_swiz8_chunk_add_d2
                #[none, none, none, none, none, none, none, none, none, some bas, some basCmp,
                  some lhs, some info.tMod32, some info.t, some (mkNatLit cL), some pL,
                  some (← mkAppM ``Slse8Ctx.hmod32 #[info.ctxPrf]),
                  some (← mkAppM ``Slse8Ctx.ht_lt #[info.ctxPrf]), some hcL]
            return (cL + 2, p)
          else throwError "slse8_eval_mvi: unexpected read selp val {zv}"
        | _ => throwError "slse8_eval_mvi: unexpected read rhs {rhsW}"
      else return (0, ← g.withContext (mkAppM ``Slse8Ctx.haddr0 #[info.ctxPrf]))
    | _ => return (0, ← g.withContext (mkAppM ``Slse8Ctx.haddr0 #[info.ctxPrf]))
  | _ => return (0, ← g.withContext (mkAppM ``Slse8Ctx.haddr0 #[info.ctxPrf]))

private def proveBucketCond8 (condE : Expr) (k32 : Nat) : Slse8M Expr := do
  let info ← read
  let cW ← (← get).goal.withContext (unfoldSymHead8 condE)
  let readE ← (← get).goal.withContext do
    match_expr cW with | SymTerm.app2 _ r _ => pure r | _ => throwError "slse8_eval_mvi: expected fsetp in bucket cond"
  let addrK ← (← get).goal.withContext (findInitSharedAddr8 readE)
  let (ck, haddrK) ← proveReadAddr8 addrK
  let haddrKN ← noteLocal8 "ak" haddrK
  let hdefKN ← noteLocal8 "dak" (← (← get).goal.withContext (mkAppM ``definedRV_of_exact #[haddrKN]))
  let sNat ← (← get).goal.withContext do
    if k32 == 0 then mkAppM ``HMod.hMod #[info.t, mkNatLit 32]
    else mkAppM ``HAdd.hAdd #[← mkAppM ``HMod.hMod #[info.t, mkNatLit 32], mkNatLit k32]
  let sInt ← (← get).goal.withContext (mkAppOptM ``Nat.cast #[some (mkConst ``Int), none, some sNat])
  let savedGoal := (← get).goal
  let ltTy ← savedGoal.withContext (mkAppM ``LT.lt #[sInt, info.ns])
  let geTy ← savedGoal.withContext (mkAppM ``LE.le #[info.ns, sInt])
  let hLtLam ← do
    let mLt ← savedGoal.withContext do
      let condEv ← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, condE]
      let bPred ← withLocalDeclD `b (mkConst ``Bool) fun bF => do
        let iteE ← mkAppM ``ite #[← mkEq bF (mkConst ``Bool.true), toExpr (1 : ℤ), toExpr (0 : ℤ)]
        mkLambdaFVars #[bF] (← mkEq condEv (← mkAppM ``Option.some #[iteE]))
      let exTy ← mkAppM ``Exists #[bPred]
      mkFreshExprMVar (← mkArrow ltTy exTy) .syntheticOpaque
    let (hLtFv, gLt) ← mLt.mvarId!.intro `hlt
    let hLseAll ← gLt.withContext (mkAppM ``Slse8Ctx.hLSE #[info.ctxPrf, sNat, mkFVar hLtFv])
    let (lseFv, gLt) ← gLt.note `hlse hLseAll
    let hp0 ← gLt.withContext (mkAppM ``And.left #[mkFVar lseFv])
    let hpRest ← gLt.withContext (mkAppM ``And.right #[mkFVar lseFv])
    let hp64 ← gLt.withContext (mkAppM ``And.left #[hpRest])
    let hxEx ← gLt.withContext (mkAppM ``And.right #[hpRest])
    let hBounds ← gLt.withContext (mkAppM ``And.intro #[hp0, hp64])
    let (exFv, gLt) ← gLt.note `hxEx hxEx
    let subgoals ← gLt.cases exFv
    let some sg0 := subgoals[0]? | throwError "slse8_eval_mvi: cases on hxEx failed"
    let gLt := sg0.mvarId
    let xF := sg0.fields[0]!
    let hxF := sg0.fields[1]!
    let (hRead, st1) ← ((proveSelpReadNum8 ck k32 haddrKN hdefKN (mkFVar hLtFv) xF hxF hBounds readE).run info).run { goal := gLt }
    let hFsetp ← st1.goal.withContext (mkAppM ``Slse8Ctx.fsetp_num_exists #[hRead])
    st1.goal.assign hFsetp
    instantiateMVars mLt
  let hGeLam ← do
    let mGe ← savedGoal.withContext do
      let condEv ← mkAppM ``evalIntRV #[info.rv, info.env, info.mem, condE]
      let eq0 ← mkEq condEv (← mkAppM ``Option.some #[toExpr (0 : ℤ)])
      mkFreshExprMVar (← mkArrow geTy eq0) .syntheticOpaque
    let (hGeFv, gGe) ← mGe.mvarId!.intro `hge
    let (hRead, st2) ← ((proveSelpReadNegInf8 ck k32 haddrKN hdefKN (mkFVar hGeFv) readE).run info).run { goal := gGe }
    let hFsetp ← st2.goal.withContext (mkAppM ``evalIntRV_fsetp_ne_neginf_neginf #[hRead])
    st2.goal.assign hFsetp
    instantiateMVars mGe
  (← get).goal.withContext (mkAppM ``And.intro #[hLtLam, hGeLam])

private partial def proveOuterMvi8 (term : Expr) : Slse8M Expr := do
  let info ← read
  let w ← (← get).goal.withContext (unfoldSymHead8 term)
  match_expr w with
  | SymTerm.const _ =>
    (← get).goal.withContext do
      mkAppM ``evalIntRV_mvi_base_ex #[info.rv, info.env, info.mem,
        ← mkAppM ``Slse8Ctx.hmaxS0 #[info.ctxPrf], ← mkAppM ``Slse8Ctx.hns0 #[info.ctxPrf]]
  | SymTerm.app3 _ condE splitE accE =>
    let hAccEx ← proveOuterMvi8 accE
    let k32 ← (← get).goal.withContext do
      if splitE == info.tMod32 then return 0
      let sw ← unfoldSymHead8 splitE
      match_expr sw with
      | SymTerm.app2 _ _ rhs =>
        let rw ← unfoldSymHead8 rhs
        match_expr rw with
        | SymTerm.const z =>
          let some zv ← slse8IntLit? z | throwError "slse8_eval_mvi: non-lit k32 {z}"
          return zv.toNat
        | _ => throwError "slse8_eval_mvi: bad splitE rhs {rw}"
      | _ => return 0
    let hSplit ← (← get).goal.withContext do
      if k32 == 0 then
        let h32 ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr (32 : ℤ), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic h32.mvarId! (← `(tactic| omega))
        mkAppM ``Slse8Ctx.eval_split0 #[info.ctxPrf, ← instantiateMVars h32]
      else
        let hk ← mkFreshExprMVar (← mkAppM ``LE.le #[toExpr ((k32 : ℤ) + 32), info.maxS]) .syntheticOpaque
        let _ ← Elab.runTactic hk.mvarId! (← `(tactic| omega))
        mkAppM ``Slse8Ctx.eval_split_off #[info.ctxPrf, mkNatLit k32, ← instantiateMVars hk]
    let hCond ← proveBucketCond8 condE k32
    (← get).goal.withContext do
      let h256Le ← proveByDecide8 (← mkAppM ``LE.le #[toExpr (256 : ℤ), toExpr ((2 : ℤ) ^ 31)])
      let hMaxLe ← mkAppM ``le_trans #[← mkAppM ``Slse8Ctx.hmaxS_le #[info.ctxPrf], h256Le]
      let lam ← withLocalDeclD `a (mkConst ``Int) fun aF => do
        let accTy := (← inferType hAccEx).getAppArgs[1]!.beta #[aF]
        withLocalDeclD `ha accTy fun haF => do
          mkLambdaFVars #[aF, haF] (← mkAppM ``evalIntRV_mvi_step #[hMaxLe, haF, hSplit, hCond])
      mkAppM ``Exists.elim #[hAccEx, lam]
  | _ => throwError "slse8_eval_mvi: unexpected outer term {w}"

elab "slse8_eval_mvi" ctxStx:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let ctxPrf ← elabTerm ctxStx none
    let ctxTy ← whnf (← inferType ctxPrf)
    let args := ctxTy.getAppArgs
    let n := args.size
    if n < 20 then throwError "slse8_eval_mvi: argument must have type Slse8Ctx, got {ctxTy}"
    let info : Slse8Info := {
      ctxPrf := ctxPrf,
      rv := args[n - 20]!, env := args[n - 19]!, mem := args[n - 18]!,
      L := args[n - 17]!, cid := args[n - 16]!, t := args[n - 15]!,
      tAct := args[n - 14]!, tRb16 := args[n - 13]!,
      tMaxIdx := args[n - 12]!, tNs := args[n - 11]!, tSeq := args[n - 10]!,
      tBmem := args[n - 9]!, tMod32 := args[n - 8]!, tAddr0 := args[n - 7]!,
      rb := args[n - 6]!, mx := args[n - 5]!, ns := args[n - 4]!,
      seq := args[n - 3]!, bMem := args[n - 2]!, maxS := args[n - 1]!
    }
    let tgt ← instantiateMVars (← g.getType)
    let term ← match_expr tgt with
      | Exists _ pred =>
        let body := pred.bindingBody!
        match_expr body with
        | And eqE _ =>
          match_expr eqE with
          | Eq _ lhs _ => pure lhs.getAppArgs.back!
          | _ => throwError "slse8_eval_mvi: goal must start with evalIntRV _ _ _ term = some res"
        | _ => throwError "slse8_eval_mvi: goal body must be conjunction"
      | _ => throwError "slse8_eval_mvi: goal must be existential"
    let (prf, st) ← ((proveOuterMvi8 term).run info).run { goal := g }
    st.goal.assign prf
    replaceMainGoal []

private partial def evalXorChain (hTid : Expr) (tExpr : Expr) (htLt : Expr) (bmStep : Nat)
    (e : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let w ← unfoldSymHead8 e
  match_expr w with
  | SymTerm.var _ =>
    let hdiv ← mkEqRefl (← mkAppM ``HDiv.hDiv #[tExpr, mkNatLit bmStep])
    return (tExpr, hTid, htLt, hdiv)
  | SymTerm.app2 _ a b =>
    let (va, pa, hvaLt, hdivA) ← evalXorChain hTid tExpr htLt bmStep a
    let bW ← unfoldSymHead8 b
    let m ← match_expr bW with
      | SymTerm.const z =>
        let some zv ← slse8IntLit? z | throwError "nv_eval_warp_max: non-lit xor mask"
        pure zv.toNat
      | _ => throwError "nv_eval_warp_max: expected const mask"
    let hm256 ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit m, mkNatLit 256])
    let hmStep ← proveByDecide8 (← mkAppM ``LT.lt #[mkNatLit m, mkNatLit bmStep])
    let p ← mkAppM ``evalIntRV_xor32_tid_step #[pa, hvaLt, hm256]
    let v ← mkAppM ``HXor.hXor #[va, mkNatLit m]
    let hvLt ← mkAppM ``xor_lt256_of_lt #[hvaLt, hm256]
    let hstepDiv ← if bmStep == 16 then mkAppOptM ``xor_div16_eq #[va, mkNatLit m, hmStep]
      else mkAppOptM ``xor_div32_eq #[va, mkNatLit m, hmStep]
    let hdiv ← mkEqTrans hstepDiv hdivA
    return (v, p, hvLt, hdiv)
  | _ => throwError "nv_eval_warp_max: unexpected tid expr {w}"

private partial def proveMaxTreeClean (hTid hCta hLane : Expr) (tExpr htLt : Expr) (bmStep : Nat)
    (e : Expr) : MetaM Expr := do
  let w ← unfoldSymHead8 e
  match_expr w with
  | SymTerm.app2 f a b =>
    let fW ← whnf f
    match_expr fW with
    | Fn2.ibin op _ =>
      if (← whnf op).isConstOf ``IBin.max then
        let pa ← proveMaxTreeClean hTid hCta hLane tExpr htLt bmStep a
        let pb ← proveMaxTreeClean hTid hCta hLane tExpr htLt bmStep b
        mkAppM ``evalIntRV_max_s32_preserve_ex #[pa, pb]
      else throwError "nv_eval_warp_max: unexpected ibin {op}"
    | Fn2.cutValue _ _ =>
      let (vt, pt, hvtLt, hdiv) ← evalXorChain hTid tExpr htLt bmStep b
      let hbd ← mkAppM' hLane #[vt, hvtLt, hdiv]
      mkAppM ``evalIntRV_cutValue_bounds #[hCta, pt, hbd]
    | _ => throwError "nv_eval_warp_max: unexpected app2 {fW}"
  | _ => throwError "nv_eval_warp_max: unexpected term {w}"

elab "nv_eval_warp_max" hTidStx:term:max hCtaStx:term:max hLaneStx:term:max htLtStx:term:max step:num : tactic => do
  let g ← getMainGoal
  g.withContext do
    let hTid ← elabTerm hTidStx none
    let hCta ← elabTerm hCtaStx none
    let hLane ← elabTerm hLaneStx none
    let htLt ← elabTerm htLtStx none
    let bmStep := step.getNat
    let htLtTy ← instantiateMVars (← inferType htLt)
    let tExpr := htLtTy.getAppArgs[2]!
    let tgt ← instantiateMVars (← g.getType)
    let term ← match_expr tgt with
      | Exists _ pred =>
        let body := pred.bindingBody!
        match_expr body with
        | And eqE _ =>
          match_expr eqE with
          | Eq _ lhs _ => pure lhs.getAppArgs.back!
          | _ => throwError "nv_eval_warp_max: bad goal"
        | _ => throwError "nv_eval_warp_max: bad goal body"
      | _ => throwError "nv_eval_warp_max: goal must be existential"
    let prf ← proveMaxTreeClean hTid hCta hLane tExpr htLt bmStep term
    g.assign prf
    replaceMainGoal []

end Slse8Tactic

end FA_3.FlashAttnFwdCombine.NonVarlen
