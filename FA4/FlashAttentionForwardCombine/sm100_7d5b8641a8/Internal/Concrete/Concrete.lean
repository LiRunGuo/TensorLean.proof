import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine.FlashAttentionForwardCombine.sm100.FlashAttentionForwardCombine
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`FlashAttentionForwardCombine` (`sm100`, `sm100_7d5b8641a8`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecPrefix` + `fpExecStmt` → `sgrid_footprint_of_fpExec_shfl_noPairStraddle`)
to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed`.

All `.cpAsync` load loops are non-global transfers (`stmtIsFootprintNonGlobal = true`), and the
only 2 global stores are:
1. `st.global.f32` (`mLSE[b, h, r]`, 1 × `w32` `OutputCell`), and
2. `st.global.v2.b32` (`mO[b, r, h, col..col+3]`, 2 × `w32` = 4 consecutive `bf16` `OutputCell`s).

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_fwd_combine
  (FlashAttentionForwardCombine_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.sm100_7d5b8641a8.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `FlashAttentionForwardCombine` (`sm100`, `sm100_7d5b8641a8`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0"

/-! ## 1. Single-`rfl` Concrete PTX Prefix & Footprint Certificate -/

private def rowIdxTerm : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 3))
    (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5))

private def totalTerm : SymTerm :=
  SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.var (.param 16 .w32))

private def s1Term : SymTerm :=
  SymTerm.app1 (.cvt false .w16 false .w32 .w32)
    (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 200 .w8)))

private def s2Term : SymTerm :=
  SymTerm.app1 (.cvt false .w16 false .w32 .w32)
    (.app1 (.cvt false .w8 false .w16 .w16) (.var (.param 201 .w8)))

private def hiTerm : SymTerm :=
  SymTerm.app2 (.ibin .mulHi ⟨.u, .w32⟩) (.var (.param 196 .w32)) rowIdxTerm

private def qTerm : SymTerm :=
  SymTerm.app2 (.shr ⟨.u, .w32⟩)
    (.app2 (.ibin .add ⟨.s, .w32⟩)
      (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) rowIdxTerm hiTerm) s1Term)
      hiTerm)
    s2Term

private def remTerm : SymTerm :=
  SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) rowIdxTerm
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) qTerm (.var (.param 192 .w32)))

private def qSelTerm : SymTerm :=
  SymTerm.app3 .selp
    (.app2 (.setp .lt ⟨.s, .w32⟩) rowIdxTerm totalTerm)
    qTerm
    (.const 4294967295)

private def cz64Term : SymTerm :=
  SymTerm.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))

private def colTerm : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
    (.app1 (.cvt false .w64 false .w32 .w32)
      (.app1 (.cvt false .w32 false .w64 .w64)
        (.app2 (.ibin .and ⟨.b, .w32⟩)
          (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2))
          (.const 124))))
    (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 7))

private def lseAddrTerm : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 152 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app3 (.madLo ⟨.s, .w64⟩)
          (.var (.param 176 .w64))
          (.app1 (.cvt true .w32 true .w64 .w64) qTerm)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 184 .w64)) cz64Term))
        (.app1 (.cvt true .w32 true .w64 .w64) remTerm))
      (.const 2))

private def oAddrTerm : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
    (.var (.param 104 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩)
        (.var (.param 128 .w64))
        (.app1 (.cvt true .w32 true .w64 .w64) remTerm)
        (.app3 (.madLo ⟨.s, .w64⟩)
          (.var (.param 136 .w64))
          (.app1 (.cvt false .w32 false .w64 .w64) qSelTerm)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64)) cz64Term)
            (.app1 (.cvt false .w32 false .w64 .w64) colTerm))))
      (.const 1))

private def checkShfl : List SymTerm → Bool
  | [.unknown] => true
  | _ => false

private def matchLseOp : SymTmaOp → Bool
  | .memStore _ _ addr .w32 1 => symTermEq addr lseAddrTerm
  | _ => false

private def matchOOp : SymTmaOp → Bool
  | .memStore _ _ addr .w32 2 => symTermEq addr oAddrTerm
  | _ => false

private def checkOps : List SymTmaOp → Bool
  | [o0, o1] => matchLseOp o0 && matchOOp o1
  | _ => false

private def checkFp : List SymTerm × Bool × Option FpExecOut → Bool
  | (ts, true, some out) => checkShfl ts && out.loops.isEmpty && checkOps out.ops
  | _ => false

private def fpRes : List SymTerm × Bool × Option FpExecOut :=
  let ad := stmtAsyncDsts body
  let (rPre, ts, stop, rest) := fpExecPrefix ad [] [] body
  (ts, stop, fpExecStmt ad [] rPre [] rest)

set_option maxHeartbeats 8000000 in
/-- Kernel-verified single-`rfl` prefix + footprint extraction over `body` (`stmt_of% ptx`):
1 prefix `shfl.sync.idx` (`[.unknown]`), 0 global-touching loops, and 2 global stores
(`mLSE` `.w32 × 1` and `mO` `.w32 × 2`). -/
private theorem checkFp_eq : checkFp fpRes = true := by
  rfl

private theorem eq_of_checkShfl {ts : List SymTerm} (h : checkShfl ts = true) :
    ts = [.unknown] := by
  match ts with
  | [.unknown] => rfl
  | [] | [.const _] | [.var _] | [.app1 _ _] | [.app2 _ _ _] | [.app3 _ _ _ _] | _ :: _ :: _ =>
    simp [checkShfl] at h

private theorem eq_of_matchLseOp {op : SymTmaOp} (h : matchLseOp op = true) :
    ∃ site pc, op = .memStore site pc lseAddrTerm .w32 1 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ _ => simp [matchLseOp] at h
  | memStore site pc addr w cnt =>
    cases w <;> try simp [matchLseOp] at h
    by_cases hc1 : cnt = 1
    · subst hc1
      simp only [matchLseOp] at h
      rw [(symTermEq_iff addr lseAddrTerm).mp h]
      exact ⟨site, pc, rfl⟩
    · exfalso; split at h <;> simp_all

private theorem eq_of_matchOOp {op : SymTmaOp} (h : matchOOp op = true) :
    ∃ site pc, op = .memStore site pc oAddrTerm .w32 2 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ _ => simp [matchOOp] at h
  | memStore site pc addr w cnt =>
    cases w <;> try simp [matchOOp] at h
    by_cases hc2 : cnt = 2
    · subst hc2
      simp only [matchOOp] at h
      rw [(symTermEq_iff addr oAddrTerm).mp h]
      exact ⟨site, pc, rfl⟩
    · exfalso; split at h <;> simp_all

private theorem mem_of_checkOps {ops : List SymTmaOp} (h : checkOps ops = true) :
    ∀ op ∈ ops,
      (∃ site pc, op = .memStore site pc lseAddrTerm .w32 1) ∨
      (∃ site pc, op = .memStore site pc oAddrTerm .w32 2) := by
  match ops with
  | [o0, o1] =>
    simp only [checkOps, Bool.and_eq_true] at h
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl
    · exact Or.inl (eq_of_matchLseOp h.1)
    · exact Or.inr (eq_of_matchOOp h.2)
  | [] | [_] | _ :: _ :: _ :: _ =>
    simp [checkOps] at h

/-! ## 2. Spec Precondition Extraction & `OutputSpanOf` Bridge -/

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Every 4-byte `w32` span covered either by a single `f32` (`w32`) `OutputCell` (`mLSE`)
or by two consecutive `bf16` (`w16`) `OutputCell`s (`mO`). -/
def OutputSpanOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  w = .w32 ∧
  (∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32 ∨
    (OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w16 ∧
     OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ ((b + 2 : ℕ) : ℤ) .w16))

private abbrev p0n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_0"
private abbrev p2n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_2"
private abbrev p3n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_3"
private abbrev p4n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_4"
private abbrev p5n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_5"
private abbrev p8n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_8"
private abbrev p9n := "kernel_cutlass_kernel_flash_attncuteflash_fwd_combineFlashAttentionForwardCombine_object_at__tensorptrf32gmemalign16o128i64div41i64div4i64div4i64div4_tensorptrf32gmemo1i64i64i64_tensorptr_0_param_9"

private theorem h_find_p0 : params.find? (·.name == p0n) = some ⟨p0n, 0, 56⟩ := rfl
private theorem h_find_p2 : params.find? (·.name == p2n) = some ⟨p2n, 104, 48⟩ := rfl
private theorem h_find_p3 : params.find? (·.name == p3n) = some ⟨p3n, 152, 40⟩ := rfl
private theorem h_find_p4 : params.find? (·.name == p4n) = some ⟨p4n, 192, 12⟩ := rfl
private theorem h_find_p5 : params.find? (·.name == p5n) = some ⟨p5n, 204, 4⟩ := rfl
private theorem h_find_p8 : params.find? (·.name == p8n) = some ⟨p8n, 224, 4⟩ := rfl
private theorem h_find_p9 : params.find? (·.name == p9n) = some ⟨p9n, 228, 4⟩ := rfl

private theorem h_mOp_sh0_str : ((Layout.Expr.var "mO_partial.shape").get (.lit 0)).toString = "mO_partial.shape[0]" := rfl
private theorem h_mOp_sh1_str : ((Layout.Expr.var "mO_partial.shape").get (.lit 1)).toString = "mO_partial.shape[1]" := rfl
private theorem h_mOp_sh3_str : ((Layout.Expr.var "mO_partial.shape").get (.lit 3)).toString = "mO_partial.shape[3]" := rfl
private theorem h_mOp_sh4_str : ((Layout.Expr.var "mO_partial.shape").get (.lit 4)).toString = "mO_partial.shape[4]" := rfl
private theorem h_mO_st0_str : ((Layout.Expr.var "mO.stride").get (.lit 0)).toString = "mO.stride[0]" := rfl
private theorem h_mO_st1_str : ((Layout.Expr.var "mO.stride").get (.lit 1)).toString = "mO.stride[1]" := rfl
private theorem h_mO_st2_str : ((Layout.Expr.var "mO.stride").get (.lit 2)).toString = "mO.stride[2]" := rfl
private theorem h_mO_st3_str : ((Layout.Expr.var "mO.stride").get (.lit 3)).toString = "mO.stride[3]" := rfl
private theorem h_mLSE_st0_str : ((Layout.Expr.var "mLSE.stride").get (.lit 0)).toString = "mLSE.stride[0]" := rfl
private theorem h_mLSE_st1_str : ((Layout.Expr.var "mLSE.stride").get (.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_mLSE_st2_str : ((Layout.Expr.var "mLSE.stride").get (.lit 2)).toString = "mLSE.stride[2]" := rfl

private theorem h_b_mOp_sh0 : binding "mO_partial.shape[0]" = some (.param p0n 8 (.int .w32 true)) := rfl
private theorem h_b_mOp_sh1 : binding "mO_partial.shape[1]" = some (.compileTime 128) := rfl
private theorem h_b_mOp_sh3 : binding "mO_partial.shape[3]" = some (.param p0n 16 (.int .w32 true)) := rfl
private theorem h_b_mOp_sh4 : binding "mO_partial.shape[4]" = some (.param p0n 20 (.int .w32 true)) := rfl
private theorem h_b_mO : binding "mO" = some (.param p2n 0 (.pointer (.float .bf16))) := rfl
private theorem h_b_mO_st0 : binding "mO.stride[0]" = some (.param p2n 24 (.int .w64 true)) := rfl
private theorem h_b_mO_st1 : binding "mO.stride[1]" = some (.compileTime 1) := rfl
private theorem h_b_mO_st2 : binding "mO.stride[2]" = some (.param p2n 32 (.int .w64 true)) := rfl
private theorem h_b_mO_st3 : binding "mO.stride[3]" = some (.param p2n 40 (.int .w64 true)) := rfl
private theorem h_b_mLSE : binding "mLSE" = some (.param p3n 0 (.pointer (.float .fp32))) := rfl
private theorem h_b_mLSE_st0 : binding "mLSE.stride[0]" = some (.compileTime 1) := rfl
private theorem h_b_mLSE_st1 : binding "mLSE.stride[1]" = some (.param p3n 24 (.int .w64 true)) := rfl
private theorem h_b_mLSE_st2 : binding "mLSE.stride[2]" = some (.param p3n 32 (.int .w64 true)) := rfl
private theorem h_b_cuseq : binding "cu_seqlens.given" = some (.compileTime 0) := rfl
private theorem h_b_seqused : binding "seqused.given" = some (.compileTime 0) := rfl
private theorem h_b_nsd : binding "num_splits_dynamic_ptr.given" = some (.compileTime 0) := rfl
private theorem h_b_num_head : binding "num_head" = some (.compileTime 16) := rfl
private theorem h_b_tile_m : binding "tile_m" = some (.compileTime 8) := rfl
private theorem h_b_ts_nb : binding "tile_sched_params.num_block" = some (.param p8n 0 (.int .w32 true)) := rfl
private theorem h_b_ts_nh : binding "tile_sched_params.num_head" = some (.compileTime 1) := rfl
private theorem h_b_ts_ns : binding "tile_sched_params.num_splits" = some (.compileTime 1) := rfl
private theorem h_b_ts_nba : binding "tile_sched_params.num_batch" = some (.param p9n 0 (.int .w32 true)) := rfl
private theorem h_b_sd_div : binding "seqlen_divmod.divisor" = some (.param p5n 0 (.int .w32 true)) := rfl
private theorem h_b_sd_ediv : binding "seqlen_divmod.encodedDivisor" = some (.param p4n 0 (.int .w32 true)) := rfl
private theorem h_b_sd_mul : binding "seqlen_divmod.multiplier" = some (.param p4n 4 (.int .w32 false)) := rfl
private theorem h_b_sd_s1 : binding "seqlen_divmod.shift1" = some (.param p4n 8 (.int .w8 false)) := rfl
private theorem h_b_sd_s2 : binding "seqlen_divmod.shift2" = some (.param p4n 9 (.int .w8 false)) := rfl

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    {srcName ptxName : String} {fieldOff : Nat} {ty : SrcType} {fp : Param} {w : Width}
    (hbind : binding srcName = some (.param ptxName fieldOff ty))
    (hfp : fp ∈ params) (hnm : fp.name = ptxName) (hw : ty.ptxWidth = some w)
    (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param (fp.offset + fieldOff) w = some (.int (paramInt L (fp.offset + fieldOff) w)) ∧
      MemRead.intAt? L.param (fp.offset + fieldOff) w = some (paramInt L (fp.offset + fieldOff) w) ∧
      0 ≤ paramInt L (fp.offset + fieldOff) w ∧ paramInt L (fp.offset + fieldOff) w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 srcName ptxName fieldOff ty hbind fp hfp hnm
  cases ty with
  | float fmt => exact absurd rfl (hnf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨_z, _hc, _h0, _hlt⟩ := h w hw
    have _hload := (fun {a} (hc : MemRead.cellAt? L.param a w = some (.int _z)) => show MemRead.load L.param a w = some (.int _z) from by unfold MemRead.load; rw [hc]; rfl) _hc
    have _hint := (fun {a} (hl : MemRead.load L.param a w = some (.int _z)) => show MemRead.intAt? L.param a w = some _z from by simp [MemRead.intAt?, hl]) _hload
    have _hp := (fun {a} (hi : MemRead.intAt? L.param a w = some _z) => show paramInt L a w = _z from by simp [paramInt, Mem.intAt?, hi]) _hint
    exact ⟨by rw [_hp]; exact _hload, by rw [_hp]; exact _hint, by rw [_hp]; exact _h0, by rw [_hp]; exact _hlt⟩

private theorem signed32_eq_nat {x : ℤ} {n : ℕ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : signedBits .w32 x = (n : ℤ)) : x = (n : ℤ) ∧ n < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem extract_nctaid_z {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    L.nctaid.z = sz.B := by
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionForwardCombine_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨hB_in, _, _, _, _, _, _, hGrid_in, _, hNumBat, _⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, Option.isSome_some, srcVarFromOpt,
    h_find_p0, h_find_p8, h_find_p9,
    h_b_cuseq, h_b_ts_nb, h_b_ts_nh, h_b_ts_ns, h_b_ts_nba, h_mOp_sh4_str, h_b_mOp_sh4] at hB_in hGrid_in hNumBat
  cases h228 : MemRead.intAt? L.param 228 .w32 with
  | none => simp [h228] at hGrid_in
  | some v228 =>
    cases h20 : MemRead.intAt? L.param 20 .w32 with
    | none => simp [h20] at hB_in
    | some v20 =>
      lowered_simp [h228, h20] at hGrid_in hNumBat hB_in
      omega

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) where
  hntid     : L.ntid = some ⟨256, 1, 1⟩
  hload_8   : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hload_16  : MemRead.load L.param 16 .w32 = some (.int (paramInt L 16 .w32))
  hload_104 : MemRead.load L.param 104 .w64 = some (.int (paramInt L 104 .w64))
  hint_104  : MemRead.intAt? L.param 104 .w64 = some (paramInt L 104 .w64)
  h104_0    : 0 ≤ paramInt L 104 .w64
  h104_64   : paramInt L 104 .w64 < 2 ^ 64
  hload_128 : MemRead.load L.param 128 .w64 = some (.int (paramInt L 128 .w64))
  hint_128  : MemRead.intAt? L.param 128 .w64 = some (paramInt L 128 .w64)
  h128_0    : 0 ≤ paramInt L 128 .w64
  h128_64   : paramInt L 128 .w64 < 2 ^ 64
  hload_136 : MemRead.load L.param 136 .w64 = some (.int (paramInt L 136 .w64))
  hint_136  : MemRead.intAt? L.param 136 .w64 = some (paramInt L 136 .w64)
  h136_0    : 0 ≤ paramInt L 136 .w64
  h136_64   : paramInt L 136 .w64 < 2 ^ 64
  hload_144 : MemRead.load L.param 144 .w64 = some (.int (paramInt L 144 .w64))
  hint_144  : MemRead.intAt? L.param 144 .w64 = some (paramInt L 144 .w64)
  h144_0    : 0 ≤ paramInt L 144 .w64
  h144_64   : paramInt L 144 .w64 < 2 ^ 64
  hload_152 : MemRead.load L.param 152 .w64 = some (.int (paramInt L 152 .w64))
  hint_152  : MemRead.intAt? L.param 152 .w64 = some (paramInt L 152 .w64)
  h152_0    : 0 ≤ paramInt L 152 .w64
  h152_64   : paramInt L 152 .w64 < 2 ^ 64
  hload_176 : MemRead.load L.param 176 .w64 = some (.int (paramInt L 176 .w64))
  hint_176  : MemRead.intAt? L.param 176 .w64 = some (paramInt L 176 .w64)
  h176_0    : 0 ≤ paramInt L 176 .w64
  h176_64   : paramInt L 176 .w64 < 2 ^ 64
  hload_184 : MemRead.load L.param 184 .w64 = some (.int (paramInt L 184 .w64))
  hint_184  : MemRead.intAt? L.param 184 .w64 = some (paramInt L 184 .w64)
  h184_0    : 0 ≤ paramInt L 184 .w64
  h184_64   : paramInt L 184 .w64 < 2 ^ 64
  hload_192 : MemRead.load L.param 192 .w32 = some (.int (paramInt L 192 .w32))
  hload_196 : MemRead.load L.param 196 .w32 = some (.int (paramInt L 196 .w32))
  h196_0    : 0 ≤ paramInt L 196 .w32
  h196_32   : paramInt L 196 .w32 < 2 ^ 32
  hload_200 : MemRead.load L.param 200 .w8 = some (.int (paramInt L 200 .w8))
  h200_0    : 0 ≤ paramInt L 200 .w8
  h200_8    : paramInt L 200 .w8 < 2 ^ 8
  hload_201 : MemRead.load L.param 201 .w8 = some (.int (paramInt L 201 .w8))
  h201_0    : 0 ≤ paramInt L 201 .w8
  h201_8    : paramInt L 201 .w8 < 2 ^ 8
  S         : ℕ
  hB_lt     : sz.B < 2 ^ 31
  hH_eq     : sz.H = 16
  hDv_eq    : sz.Dv = 128
  hseq_eq   : ∀ b : Fin sz.B, sz.seqlen_q b = S
  h8_eq     : paramInt L 8 .w32 = (S : ℤ)
  h16_eq    : paramInt L 16 .w32 = 16
  h192_eq   : paramInt L 192 .w32 = (S : ℤ)
  hSH_lt    : S * 16 < 2 ^ 31
  hgx       : L.nctaid.x = (S * 16 + 7) / 8
  hgy       : L.nctaid.y = 1
  hgz       : L.nctaid.z = sz.B
  hdivmod   : 1 ≤ S → ∀ n : ℕ, n < 2 ^ 31 →
    let high : ℤ := ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32
    ((((n : ℤ) - high) / 2 ^ (paramInt L 200 .w8).toNat + high) / 2 ^ (paramInt L 201 .w8).toNat) =
      ((n / S : ℕ) : ℤ)

set_option maxHeartbeats 1600000 in
private noncomputable def extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hBpos : 0 < sz.B)
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have f8   := cuda_param_facts hC (srcName := "mO_partial.shape[0]") (fp := params[0]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f16  := cuda_param_facts hC (srcName := "mO_partial.shape[3]") (fp := params[0]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f20  := cuda_param_facts hC (srcName := "mO_partial.shape[4]") (fp := params[0]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f104 := cuda_param_facts hC (srcName := "mO") (fp := params[2]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f128 := cuda_param_facts hC (srcName := "mO.stride[0]") (fp := params[2]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f136 := cuda_param_facts hC (srcName := "mO.stride[2]") (fp := params[2]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f144 := cuda_param_facts hC (srcName := "mO.stride[3]") (fp := params[2]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f152 := cuda_param_facts hC (srcName := "mLSE") (fp := params[3]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f176 := cuda_param_facts hC (srcName := "mLSE.stride[1]") (fp := params[3]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f184 := cuda_param_facts hC (srcName := "mLSE.stride[2]") (fp := params[3]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f192 := cuda_param_facts hC (srcName := "seqlen_divmod.encodedDivisor") (fp := params[4]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f196 := cuda_param_facts hC (srcName := "seqlen_divmod.multiplier") (fp := params[4]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f200 := cuda_param_facts hC (srcName := "seqlen_divmod.shift1") (fp := params[4]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  have f201 := cuda_param_facts hC (srcName := "seqlen_divmod.shift2") (fp := params[4]'(by decide)) rfl (by simp [params]) rfl rfl (fun _ h => nomatch h)
  simp only [params, List.getElem_cons_zero, List.getElem_cons_succ, Width.bits,
    Nat.zero_add, Nat.add_zero, Nat.reduceAdd, Int.reducePow] at f8 f16 f20 f104 f128 f136 f144 f152 f176 f184 f192 f196 f200 f201
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionForwardCombine_spec, Spec.Lowering.lower] at hpre
  rcases hpre with ⟨_, hLow⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
  rcases hLow with ⟨hB_in, hH_in, hDv_in, _, _, hSeq_in, _, hGrid_in,
    hNumBlk, hNumBat, hNH_eq, _, _, hSD_div, _, _, hFDV2_seq, _, _, hFDV2_enc, _, _,
    _, _, hSH_bound, _⟩
  dsimp only [Layout.Expr.fastDivmodV2Encoding] at hFDV2_enc
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, Option.isSome_some, srcVarFromOpt,
    show "seqlen_divmod" ++ ".divisor" = "seqlen_divmod.divisor" from rfl,
    show "seqlen_divmod" ++ ".encodedDivisor" = "seqlen_divmod.encodedDivisor" from rfl,
    h_find_p0, h_find_p4, h_find_p5, h_find_p8, h_find_p9,
    h_b_cuseq, h_b_seqused, h_b_nsd, h_b_num_head, h_b_tile_m,
    h_b_ts_nb, h_b_ts_nh, h_b_ts_ns, h_b_ts_nba,
    h_mOp_sh0_str, h_mOp_sh1_str, h_mOp_sh3_str, h_mOp_sh4_str,
    h_b_mOp_sh0, h_b_mOp_sh1, h_b_mOp_sh3, h_b_mOp_sh4,
    h_b_sd_div, h_b_sd_ediv, f8.2.1, f16.2.1, f20.2.1, f192.2.1] at hB_in hH_in hDv_in hSeq_in hGrid_in hNumBlk hNumBat hNH_eq hSD_div hFDV2_enc hSH_bound
  have hB_lt : sz.B < 2 ^ 31 := (signed32_eq_nat f20.2.2.1 f20.2.2.2 (by omega)).2
  have h16_signed : signedBits .w32 (paramInt L 16 .w32) = 16 := by omega
  have h16_eq : paramInt L 16 .w32 = 16 := (signed32_eq_nat f16.2.2.1 f16.2.2.2 h16_signed).1
  have hH_eq : sz.H = 16 := by omega
  have hDv_eq : sz.Dv = 128 := by omega
  have h8_nn : 0 ≤ signedBits .w32 (paramInt L 8 .w32) := by
    have h0 := hSeq_in ⟨0, hBpos⟩; omega
  have ⟨h8_31, h8_s⟩ := (signedBits_nonneg_iff_of_fits f8.2.2.1 (by simp [Width.bits]; exact f8.2.2.2)).mp h8_nn
  set S : ℕ := (paramInt L 8 .w32).toNat
  have h8_eq : paramInt L 8 .w32 = (S : ℤ) := by dsimp [S]; omega
  have hSH_lt : S * 16 < 2 ^ 31 := by
    rw [h8_s, h16_signed, h8_eq] at hSH_bound; omega
  have hseq_eq : ∀ b : Fin sz.B, sz.seqlen_q b = S := fun b => by
    have hb := hSeq_in b; omega
  have h192_signed : signedBits .w32 (paramInt L 192 .w32) = (S : ℤ) := by
    cases h204 : MemRead.intAt? L.param 204 .w32 with
    | none => simp [h204] at hSD_div
    | some v204 =>
      lowered_simp [h204] at hSD_div hFDV2_enc
      omega
  have h192_eq : paramInt L 192 .w32 = (S : ℤ) :=
    (signed32_eq_nat f192.2.2.1 f192.2.2.2 h192_signed).1
  have hgx : L.nctaid.x = (S * 16 + 7) / 8 := by
    cases h224 : MemRead.intAt? L.param 224 .w32 with
    | none => simp [h224] at hGrid_in
    | some v224 =>
      lowered_simp [h224] at hGrid_in hNumBlk
      rw [h8_s, h16_signed, h8_eq, Int.tdiv_eq_ediv_of_nonneg (by omega)] at hNumBlk
      omega
  have hgy : L.nctaid.y = 1 := by omega
  have hgz : L.nctaid.z = sz.B := by
    cases h228 : MemRead.intAt? L.param 228 .w32 with
    | none => simp [h228] at hGrid_in
    | some v228 =>
      lowered_simp [h228] at hGrid_in hNumBat
      omega
  have hdivmod : 1 ≤ S → ∀ n : ℕ, n < 2 ^ 31 →
      let high : ℤ := ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32
      ((((n : ℤ) - high) / 2 ^ (paramInt L 200 .w8).toNat + high) / 2 ^ (paramInt L 201 .w8).toNat) =
        ((n / S : ℕ) : ℤ) := by
    intro hS1 n hn
    dsimp only [Layout.Expr.fastDivmodV2] at hFDV2_seq
    have hfn := hFDV2_seq ⟨⟨n, hn⟩, PUnit.unit⟩
    have hpow1_pos : (0 : ℤ) < 2 ^ (paramInt L 200 .w8).toNat := by positivity
    have hpow2_pos : (0 : ℤ) < 2 ^ (paramInt L 201 .w8).toNat := by positivity
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, Option.isSome_some, srcVarFromOpt, h_find_p4, h_find_p5,
      show "seqlen_divmod" ++ ".divisor" = "seqlen_divmod.divisor" from rfl,
      show "seqlen_divmod" ++ ".multiplier" = "seqlen_divmod.multiplier" from rfl,
      show "seqlen_divmod" ++ ".shift1" = "seqlen_divmod.shift1" from rfl,
      show "seqlen_divmod" ++ ".shift2" = "seqlen_divmod.shift2" from rfl,
      h_b_sd_div, h_b_sd_mul, h_b_sd_s1, h_b_sd_s2, f196.2.1, f200.2.1, f201.2.1,
      show ¬(paramInt L 200 .w8 < 0) by omega, show ¬(paramInt L 201 .w8 < 0) by omega,
      ne_of_gt hpow1_pos, ne_of_gt hpow2_pos] at hfn
    cases h204 : MemRead.intAt? L.param 204 .w32 with
    | none => simp [h204] at hSD_div
    | some v204 =>
      lowered_simp [h204] at hSD_div hfn
      have hdiv_eq : signedBits .w32 v204 = (S : ℤ) := by omega
      rw [hdiv_eq] at hfn
      have hS0 : (S : ℤ) ≠ 0 := by omega
      have hS1z : (1 : ℤ) ≤ (S : ℤ) := by omega
      have hnotlt : ¬((S : ℤ) < 1) := by omega
      lowered_simp [f200.2.2.1, f201.2.2.1, hS0, hS1z, hnotlt] at hfn
      have hmul_nn : (0 : ℤ) ≤ (n : ℤ) * paramInt L 196 .w32 :=
        mul_nonneg (Int.natCast_nonneg n) f196.2.2.1
      have hhigh_eq : ((n : ℤ) * paramInt L 196 .w32).tdiv 4294967296 =
          ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 := by
        rw [Int.tdiv_eq_ediv_of_nonneg hmul_nn]; norm_num
      have hhigh_le : ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 ≤ (n : ℤ) := by
        have h196l : paramInt L 196 .w32 < 2 ^ 32 := f196.2.2.2
        have : (n : ℤ) * paramInt L 196 .w32 ≤ (n : ℤ) * 2 ^ 32 := by nlinarith
        exact Int.ediv_le_of_le_mul (by positivity) (by linarith)
      have hhigh_nn : (0 : ℤ) ≤ ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 :=
        Int.ediv_nonneg hmul_nn (by positivity)
      have hsub_nn : (0 : ℤ) ≤ (n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 := by linarith
      have htdiv1 : ((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32).tdiv
          (2 ^ (paramInt L 200 .w8).toNat) =
          ((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat :=
        Int.tdiv_eq_ediv_of_nonneg hsub_nn
      have hadd_nn : (0 : ℤ) ≤
          ((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat +
            ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32 :=
        add_nonneg (Int.ediv_nonneg hsub_nn (le_of_lt hpow1_pos)) hhigh_nn
      have htdiv2 : (((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat +
            ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32).tdiv (2 ^ (paramInt L 201 .w8).toNat) =
          (((n : ℤ) - ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 200 .w8).toNat +
            ((n : ℤ) * paramInt L 196 .w32) / 2 ^ 32) / 2 ^ (paramInt L 201 .w8).toNat :=
        Int.tdiv_eq_ediv_of_nonneg hadd_nn
      have hrhs : ((n : ℤ)).tdiv (S : ℤ) = ((n / S : ℕ) : ℤ) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg n), Int.natCast_ediv]
      rw [hhigh_eq, htdiv1, htdiv2, hrhs] at hfn
      exact hfn
  exact ⟨hC.1, f8.1, f16.1,
    f104.1, f104.2.1, f104.2.2.1, f104.2.2.2,
    f128.1, f128.2.1, f128.2.2.1, f128.2.2.2,
    f136.1, f136.2.1, f136.2.2.1, f136.2.2.2,
    f144.1, f144.2.1, f144.2.2.1, f144.2.2.2,
    f152.1, f152.2.1, f152.2.2.1, f152.2.2.2,
    f176.1, f176.2.1, f176.2.2.1, f176.2.2.2,
    f184.1, f184.2.1, f184.2.2.1, f184.2.2.2,
    f192.1, f196.1, f196.2.2.1, f196.2.2.2,
    f200.1, f200.2.2.1, f200.2.2.2,
    f201.1, f201.2.2.1, f201.2.2.2,
    S, hB_lt, hH_eq, hDv_eq, hseq_eq, h8_eq, h16_eq, h192_eq, hSH_lt, hgx, hgy, hgz, hdivmod⟩

private theorem mLSE_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h r : ℕ}
    (hb : b < sz.B) (hh : h < sz.H) (hr : r < sz.seqlen_q ⟨b, hb⟩) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 152 .w64 + ((r : ℤ) +
        (h : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 184 .w64)) * 4) .w32 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashAttentionForwardCombine_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨r, hr⟩, ⟨⟩⟩, .float .fp32, ?_, rfl⟩
  dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
    Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  simp only [cast_eq, Option.map_some]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, h_find_p3,
    h_b_cuseq, h_b_mLSE, h_mLSE_st0_str, h_mLSE_st1_str, h_mLSE_st2_str,
    h_b_mLSE_st0, h_b_mLSE_st1, h_b_mLSE_st2, F.hint_152, F.hint_176, F.hint_184]
  rfl

private theorem mO_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b r h e : ℕ}
    (hb : b < sz.B) (hr : r < sz.seqlen_q ⟨b, hb⟩) (hh : h < sz.H) (he : e < sz.Dv) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 104 .w64 + ((r : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
        (e : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2) .w16 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashAttentionForwardCombine_spec]
  refine ⟨_, rfl, _, List.Mem.head _, _, rfl,
    ⟨⟨b, hb⟩, ⟨r, hr⟩, ⟨h, hh⟩, ⟨e, he⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.TensorLayout.withBuffer,
    Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  simp only [cast_eq, Option.map_some]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, h_find_p2,
    h_b_cuseq, h_b_mO, h_mO_st0_str, h_mO_st1_str, h_mO_st2_str, h_mO_st3_str,
    h_b_mO_st0, h_b_mO_st1, h_b_mO_st2, h_b_mO_st3, F.hint_104, F.hint_128, F.hint_136, F.hint_144]
  rfl

/-! ## 3. Direct Concrete Term Evaluation (`lseAddrTerm`, `oAddrTerm`) -/

private theorem dim3_pos_lt {d : Dim3} {k : ℕ} (hk : k < d.size) :
    (d.pos k).x < d.x ∧ (d.pos k).y < d.y ∧ (d.pos k).z < d.z := by
  have hx : 0 < d.x := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h
    simp [Dim3.size, h] at hk
  have hy : 0 < d.y := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h
    simp [Dim3.size, h] at hk
  have hxy : 0 < d.x * d.y := Nat.mul_pos hx hy
  refine ⟨Nat.mod_lt _ hx, Nat.mod_lt _ hy, ?_⟩
  simp only [Dim3.pos, Dim3.size] at hk ⊢
  exact (Nat.div_lt_iff_lt_mul hxy).mpr (by rw [Nat.mul_comm]; exact hk)

private theorem land124_shl2 {tx : ℕ} (htx : tx < 256) :
    ((tx * 4) &&& 124) = (tx % 32) * 4 := by
  have : ∀ n : Fin 256, ((n.val * 4) &&& 124) = (n.val % 32) * 4 := by decide
  exact this ⟨tx, htx⟩

private theorem shr_min32 {x s : ℤ} (hx0 : 0 ≤ x) (hxl : x < 2 ^ 32) (hs0 : 0 ≤ s) :
    x / 2 ^ (min s.toNat 32) = x / 2 ^ s.toNat := by
  rcases le_or_gt s.toNat 32 with hle | hgt
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (le_of_lt hgt), Int.ediv_eq_zero_of_lt hx0 hxl,
      Int.ediv_eq_zero_of_lt hx0
        (lt_of_lt_of_le hxl (by exact_mod_cast Nat.pow_le_pow_right (by decide) (le_of_lt hgt)))]

private theorem eval_var {env : Var → Option ℤ} {v : Var} {z : ℤ}
    (h : env v = some z) : (SymTerm.var v).eval env = some z := h

private theorem eval_app2 {env : Var → Option ℤ} {f : Fn2} {a b : SymTerm} {za zb : ℤ}
    (ha : a.eval env = some za) (hb : b.eval env = some zb) :
    (SymTerm.app2 f a b).eval env = f.eval za zb := by
  unfold SymTerm.eval; rw [ha, hb]; rfl

private theorem eval_app3 {env : Var → Option ℤ} {f : Fn3} {a b c : SymTerm} {za zb zc : ℤ}
    (ha : a.eval env = some za) (hb : b.eval env = some zb) (hc : c.eval env = some zc) :
    (SymTerm.app3 f a b c).eval env = f.eval za zb zc := by
  cases f with
  | selp =>
    simp only [SymTerm.eval, ha, hb, hc, Bind.bind, Option.bind_some, Fn3.eval]
    split_ifs <;> rfl
  | _ => unfold SymTerm.eval; rw [ha, hb, hc]; rfl

private theorem eval_cvt_u {env : Var → Option ℤ} {t : SymTerm} {w1 w2 : Width} {z : ℤ}
    (ht : t.eval env = some z) (h0 : 0 ≤ z) (h1 : z < 2 ^ w1.bits) (h2 : z < 2 ^ w2.bits) :
    (SymTerm.app1 (.cvt false w1 false w2 w2) t).eval env = some z := by
  unfold SymTerm.eval; rw [ht]
  simp only [Bind.bind, Option.bind_some, Fn1.evalIn, Fn1.eval,
    Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
  rw [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0 h2, Int.emod_eq_of_lt h0 h2]

private theorem eval_cvt_s32_s64 {env : Var → Option ℤ} {t : SymTerm} {z : ℤ}
    (ht : t.eval env = some z) (h0 : 0 ≤ z) (h1 : z < 2 ^ 31) :
    (SymTerm.app1 (.cvt true .w32 true .w64 .w64) t).eval env = some z := by
  unfold SymTerm.eval; rw [ht]
  simp only [Bind.bind, Option.bind_some, Fn1.evalIn, Fn1.eval, Width.bits,
    show (true = true ∧ Width.w32 ≠ Width.w64) = True from by decide,
    show (Width.w64 ≠ Width.w64) = False from by decide, and_false,
    ↓reduceIte, Option.some.injEq]
  rw [Int.emod_eq_of_lt h0 (by omega),
      toSigned_eq_self (w := .w32) h0 (by simp only [Width.bits]; omega),
      Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega)]

private theorem eval_addrs {L : Launch 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    {cx cy cz tx : ℕ} (hcx_lt : cx < L.nctaid.x) (hcy_lt : cy < L.nctaid.y)
    (hcz_lt : cz < L.nctaid.z) (htx_lt : tx < 256)
    (env : Var → Option ℤ)
    (hcx : env (.sreg .ctaidX) = some (cx : ℤ))
    (hcy : env (.sreg .ctaidY) = some (cy : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cz : ℤ))
    (htx : env (.sreg .tidX) = some (tx : ℤ))
    (hp8 : env (.param 8 .w32) = some (paramInt L 8 .w32))
    (hp16 : env (.param 16 .w32) = some (paramInt L 16 .w32))
    (hp104 : env (.param 104 .w64) = some (paramInt L 104 .w64))
    (hp128 : env (.param 128 .w64) = some (paramInt L 128 .w64))
    (hp136 : env (.param 136 .w64) = some (paramInt L 136 .w64))
    (hp144 : env (.param 144 .w64) = some (paramInt L 144 .w64))
    (hp152 : env (.param 152 .w64) = some (paramInt L 152 .w64))
    (hp176 : env (.param 176 .w64) = some (paramInt L 176 .w64))
    (hp184 : env (.param 184 .w64) = some (paramInt L 184 .w64))
    (hp192 : env (.param 192 .w32) = some (paramInt L 192 .w32))
    (hp196 : env (.param 196 .w32) = some (paramInt L 196 .w32))
    (hp200 : env (.param 200 .w8) = some (paramInt L 200 .w8))
    (hp201 : env (.param 201 .w8) = some (paramInt L 201 .w8)) :
    let rowIdx : ℕ := cx * 8 + tx / 32
    let q : ℕ := rowIdx / F.S
    let rem : ℕ := rowIdx % F.S
    let col : ℕ := (tx % 32) * 4
    1 ≤ F.S ∧ q < 16 ∧ rem < F.S ∧ col + 3 < 128 ∧
    lseAddrTerm.eval env = some ((paramInt L 152 .w64 + ((rem : ℤ) +
      (q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64)) * 4) % 2 ^ 64) ∧
    oAddrTerm.eval env = some ((paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
      (col : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2) % 2 ^ 64) := by
  intro rowIdx q rem col
  have hS1 : 1 ≤ F.S := by have := F.hgx; omega
  have hcy0 : cy = 0 := by have := F.hgy; omega
  have hSH : F.S * 16 < 2 ^ 31 := F.hSH_lt
  have hrow_lt_SH : rowIdx < F.S * 16 := by
    have := F.hgx; dsimp only [rowIdx]; omega
  have hrow_lt31 : rowIdx < 2 ^ 31 := by omega
  have hq_lt16 : q < 16 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hrem_ltS : rem < F.S := Nat.mod_lt _ (by omega)
  have hcol_lt : col + 3 < 128 := by dsimp only [col]; omega
  have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have hq_lt16z : (q : ℤ) < 16 := by exact_mod_cast hq_lt16
  have hrem_nn : (0 : ℤ) ≤ (rem : ℤ) := Int.natCast_nonneg rem
  have hrem_lt31z : (rem : ℤ) < 2 ^ 31 := by
    have : rem < 2 ^ 31 := by omega
    exact_mod_cast this
  have hcol_nn : (0 : ℤ) ≤ (col : ℤ) := Int.natCast_nonneg col
  have hcol_lt128z : (col : ℤ) < 128 := by
    have : col < 128 := by omega
    exact_mod_cast this
  have hcz_lt31 : cz < 2 ^ 31 := by have := F.hgz; have := F.hB_lt; omega
  -- 1. Evaluate `rowIdxTerm`
  have hrow_ev : rowIdxTerm.eval env = some (rowIdx : ℤ) := by
    simp only [rowIdxTerm, SymTerm.eval, hcx, htx, Option.bind_eq_bind, Option.bind_some,
      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
      show (Basic.b = Basic.s) = False from by decide,
      show (Basic.u = Basic.s) = False from by decide,
      ↓reduceIte, show min (3 : ℤ).toNat 32 = 3 from rfl,
      show min (5 : ℤ).toNat 32 = 5 from rfl, Option.some.injEq]
    have h1 : ((cx : ℤ) * 2 ^ 3) % (2 ^ 32 : ℤ) = ((cx * 8 : ℕ) : ℤ) := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; ring
    have h2 : ((tx : ℤ) / 2 ^ 5) % (2 ^ 32 : ℤ) = ((tx / 32 : ℕ) : ℤ) := by
      have : (tx : ℤ) / 2 ^ 5 = ((tx / 32 : ℕ) : ℤ) := by omega
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1, h2,
      toSigned_eq_self (z := ((cx * 8 : ℕ) : ℤ)) (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (z := ((tx / 32 : ℕ) : ℤ)) (by omega) (by simp [Width.bits]; omega)]
    have h3 : ((cx * 8 : ℕ) : ℤ) + ((tx / 32 : ℕ) : ℤ) = (rowIdx : ℤ) := by
      dsimp only [rowIdx]; push_cast; omega
    rw [h3, Int.emod_eq_of_lt (by omega) (by omega)]
  -- 2. Evaluate `totalTerm`
  have htot_ev : totalTerm.eval env = some ((F.S * 16 : ℕ) : ℤ) := by
    simp only [totalTerm, SymTerm.eval, hp8, hp16, F.h8_eq, F.h16_eq, Option.bind_eq_bind, Option.bind_some,
      Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    rw [toSigned_eq_self (z := (F.S : ℤ)) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (z := 16) (by decide) (by decide)]
    have h1 : (F.S : ℤ) * 16 = ((F.S * 16 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
  -- 3. Evaluate `s1Term` and `s2Term`
  have hs1_ev : s1Term.eval env = some (paramInt L 200 .w8) := by
    have h0 := F.h200_0; have h8 := F.h200_8
    unfold s1Term
    exact eval_cvt_u (eval_cvt_u (eval_var hp200) h0 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega))
      h0 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hs2_ev : s2Term.eval env = some (paramInt L 201 .w8) := by
    have h0 := F.h201_0; have h8 := F.h201_8
    unfold s2Term
    exact eval_cvt_u (eval_cvt_u (eval_var hp201) h0 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega))
      h0 (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  -- 4. Evaluate `qTerm` (FastDivmodV2)
  set high : ℤ := ((rowIdx : ℤ) * paramInt L 196 .w32) / 2 ^ 32
  have h196_0 := F.h196_0; have h196_32 := F.h196_32
  have hmul_nn : (0 : ℤ) ≤ (rowIdx : ℤ) * paramInt L 196 .w32 := by positivity
  have hhigh_nn : 0 ≤ high := Int.ediv_nonneg hmul_nn (by positivity)
  have hhigh_le : high ≤ (rowIdx : ℤ) := by
    have : (rowIdx : ℤ) * paramInt L 196 .w32 ≤ (rowIdx : ℤ) * 2 ^ 32 := by nlinarith
    exact Int.ediv_le_of_le_mul (by positivity) (by linarith)
  have hhi_ev : hiTerm.eval env = some high := by
    unfold hiTerm
    rw [eval_app2 (eval_var hp196) hrow_ev]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some,
      show (Basic.u = Basic.s) = False from by decide, ↓reduceIte, Option.some.injEq]
    rw [show paramInt L 196 .w32 * (rowIdx : ℤ) = (rowIdx : ℤ) * paramInt L 196 .w32 by ring,
        Int.emod_eq_of_lt hhigh_nn (by omega)]
  set v1 : ℤ := ((rowIdx : ℤ) - high) / 2 ^ (paramInt L 200 .w8).toNat
  have hv1_nn : 0 ≤ v1 := Int.ediv_nonneg (by omega) (by positivity)
  have hv1_le : v1 ≤ (rowIdx : ℤ) - high := Int.ediv_le_self _ (by omega)
  have hq_ev : qTerm.eval env = some (q : ℤ) := by
    have hsub : (SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) rowIdxTerm hiTerm).eval env = some ((rowIdx : ℤ) - high) := by
      rw [eval_app2 hrow_ev hhi_ev]
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
      rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
          Int.emod_eq_of_lt (by omega) (by omega)]
    have hshr1 : (SymTerm.app2 (.shr ⟨.u, .w32⟩)
        (.app2 (.ibin .sub ⟨.s, .w32⟩) rowIdxTerm hiTerm) s1Term).eval env = some v1 := by
      rw [eval_app2 hsub hs1_ev]
      simp only [Fn2.eval, ITy.read, Width.bits, show (Basic.u = Basic.s) = False from by decide,
        ↓reduceIte, Option.some.injEq]
      rw [shr_min32 (by omega) (by omega) F.h200_0, Int.emod_eq_of_lt hv1_nn (by omega)]
    have hadd : (SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) rowIdxTerm hiTerm) s1Term) hiTerm).eval env =
        some (v1 + high) := by
      rw [eval_app2 hshr1 hhi_ev]
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
      rw [toSigned_eq_self (w := .w32) hv1_nn (by simp [Width.bits]; omega),
          toSigned_eq_self (w := .w32) hhigh_nn (by simp [Width.bits]; omega),
          Int.emod_eq_of_lt (by omega) (by omega)]
    unfold qTerm
    rw [eval_app2 hadd hs2_ev]
    simp only [Fn2.eval, ITy.read, Width.bits, show (Basic.u = Basic.s) = False from by decide,
      ↓reduceIte, Option.some.injEq]
    rw [shr_min32 (by omega) (by omega) F.h201_0, F.hdivmod hS1 rowIdx hrow_lt31]
    change (q : ℤ) % 2 ^ 32 = (q : ℤ)
    exact Int.emod_eq_of_lt hq_nn (by omega)
  -- 5. Evaluate `remTerm` and `qSelTerm`
  have hrem_ev : remTerm.eval env = some (rem : ℤ) := by
    have hmul : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) qTerm (.var (.param 192 .w32))).eval env =
        some ((q * F.S : ℕ) : ℤ) := by
      rw [eval_app2 hq_ev (show (SymTerm.var (.param 192 .w32)).eval env = some (F.S : ℤ) from F.h192_eq ▸ hp192)]
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
      rw [toSigned_eq_self (w := .w32) hq_nn (by simp [Width.bits]; omega),
          toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega)]
      have hle : q * F.S ≤ rowIdx := Nat.div_mul_le_self rowIdx F.S
      have h1 : (q : ℤ) * (F.S : ℤ) = ((q * F.S : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    unfold remTerm
    rw [eval_app2 hrow_ev hmul]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    have hle : q * F.S ≤ rowIdx := Nat.div_mul_le_self rowIdx F.S
    rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega)]
    have hdm : q * F.S + rem = rowIdx := by
      have := Nat.div_add_mod rowIdx F.S
      dsimp only [q, rem]; rw [Nat.mul_comm]; exact this
    have hsub : (rowIdx : ℤ) - ((q * F.S : ℕ) : ℤ) = (rem : ℤ) := by omega
    rw [hsub, Int.emod_eq_of_lt hrem_nn (by omega)]
  have hqSel_ev : qSelTerm.eval env = some (q : ℤ) := by
    have hcmp : (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩) rowIdxTerm totalTerm).eval env = some 1 := by
      rw [eval_app2 hrow_ev htot_ev]
      simp only [Fn2.eval, ITy.read, ↓reduceIte, Option.some.injEq]
      rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
          toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega)]
      have hlt : (rowIdx : ℤ) < (F.S : ℤ) * 16 := by exact_mod_cast hrow_lt_SH
      simp [Cmp.eval, hlt]
    unfold qSelTerm
    rw [eval_app3 hcmp hq_ev rfl]
    rfl
  -- 6. Evaluate `cz64Term` and `colTerm`
  have hcz64_ev : cz64Term.eval env = some (cz : ℤ) := by
    unfold cz64Term
    exact eval_cvt_u (eval_var hcz) (by omega) (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hcol_ev : colTerm.eval env = some (col : ℤ) := by
    have hshl2 : (SymTerm.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)).eval env =
        some ((tx * 4 : ℕ) : ℤ) := by
      rw [eval_app2 (eval_var htx) rfl]
      simp only [Fn2.eval, ITy.read, Width.bits, show (Basic.b = Basic.s) = False from by decide,
        ↓reduceIte, show min (2 : ℤ).toNat 32 = 2 from rfl, Option.some.injEq]
      have h1 : (tx : ℤ) * 2 ^ 2 = ((tx * 4 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    have hand124 : (SymTerm.app2 (.ibin .and ⟨.b, .w32⟩)
        (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)) (.const 124)).eval env =
        some (col : ℤ) := by
      rw [eval_app2 hshl2 rfl]
      simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, bitsOf,
        show (Basic.b = Basic.s) = False from by decide, ↓reduceIte, Option.some.injEq]
      rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ ((tx * 4 : ℕ) : ℤ)) (by omega),
          show (124 : ℤ) % 2 ^ 32 = 124 from rfl]
      have h1 : (((tx * 4 : ℕ) : ℤ).toNat &&& (124 : ℤ).toNat) = col := by
        simp only [Int.toNat_natCast, show (124 : ℤ).toNat = 124 from rfl]
        exact land124_shl2 htx_lt
      rw [h1, Int.emod_eq_of_lt hcol_nn (by omega)]
    have hcy7 : (SymTerm.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 7)).eval env = some 0 := by
      simp [SymTerm.eval, hcy, hcy0, Fn2.eval, ITy.read, Width.bits]
    have hcol_cvt : (SymTerm.app1 (.cvt false .w64 false .w32 .w32)
        (.app1 (.cvt false .w32 false .w64 .w64)
          (.app2 (.ibin .and ⟨.b, .w32⟩)
            (.app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .tidX)) (.const 2)) (.const 124)))).eval env =
        some (col : ℤ) :=
      eval_cvt_u
        (eval_cvt_u hand124 hcol_nn (by simp [Width.bits]; omega) (by simp [Width.bits]; omega))
        hcol_nn (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
    unfold colTerm
    rw [eval_app2 hcol_cvt hcy7]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    rw [toSigned_eq_self (w := .w32) hcol_nn (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (z := 0) (by decide) (by decide), add_zero,
        Int.emod_eq_of_lt hcol_nn (by omega)]
  -- 7. Evaluate `lseAddrTerm` and `oAddrTerm`
  have hcvt_q : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) qTerm).eval env = some (q : ℤ) :=
    eval_cvt_s32_s64 hq_ev hq_nn (by omega)
  have hcvt_rem : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) remTerm).eval env = some (rem : ℤ) :=
    eval_cvt_s32_s64 hrem_ev hrem_nn hrem_lt31z
  have hcvt_qSel : (SymTerm.app1 (.cvt false .w32 false .w64 .w64) qSelTerm).eval env = some (q : ℤ) :=
    eval_cvt_u hqSel_ev hq_nn (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hcvt_col : (SymTerm.app1 (.cvt false .w32 false .w64 .w64) colTerm).eval env = some (col : ℤ) :=
    eval_cvt_u hcol_ev hcol_nn (by simp [Width.bits]; omega) (by simp [Width.bits]; omega)
  have hts_mod : ∀ x : ℤ, toSigned .w64 x ≡ x [ZMOD (2 ^ 64 : ℤ)] :=
    fun x => toSigned_emod .w64 x
  have hsb_mod : ∀ x : ℤ, signedBits .w64 x ≡ x [ZMOD (2 ^ 64 : ℤ)] := fun x => by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 x
  have hmod_self : ∀ x : ℤ, x % (2 ^ 64 : ℤ) ≡ x [ZMOD (2 ^ 64 : ℤ)] :=
    fun x => Int.mod_modEq x (2 ^ 64)
  have hlse_ev : lseAddrTerm.eval env = some ((paramInt L 152 .w64 + ((rem : ℤ) +
      (q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64)) * 4) % 2 ^ 64) := by
    have hmul : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 184 .w64)) cz64Term).eval env =
        some ((toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) := by
      rw [eval_app2 (eval_var hp184) hcz64_ev]
      simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]
    have hmad : (SymTerm.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 176 .w64))
        (.app1 (.cvt true .w32 true .w64 .w64) qTerm)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 184 .w64)) cz64Term)).eval env =
        some ((paramInt L 176 .w64 * (q : ℤ) +
          (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64) := by
      rw [eval_app3 (eval_var hp176) hcvt_q hmul]
      simp [Fn3.eval, Width.bits]
    have hadd : (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 176 .w64))
          (.app1 (.cvt true .w32 true .w64 .w64) qTerm)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 184 .w64)) cz64Term))
        (.app1 (.cvt true .w32 true .w64 .w64) remTerm)).eval env =
        some ((toSigned .w64 ((paramInt L 176 .w64 * (q : ℤ) +
            (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64) +
          toSigned .w64 (rem : ℤ)) % 2 ^ 64) := by
      rw [eval_app2 hmad hcvt_rem]
      simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]
    have hshl : (SymTerm.app2 (.shl ⟨.b, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 176 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) qTerm)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 184 .w64)) cz64Term))
          (.app1 (.cvt true .w32 true .w64 .w64) remTerm)) (.const 2)).eval env =
        some (((toSigned .w64 ((paramInt L 176 .w64 * (q : ℤ) +
            (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64) +
          toSigned .w64 (rem : ℤ)) % 2 ^ 64 * 4) % 2 ^ 64) := by
      rw [eval_app2 hadd rfl]
      simp [Fn2.eval, ITy.read, Width.bits]
    unfold lseAddrTerm
    rw [eval_app2 (eval_var hp152) hshl]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    change _ ≡ _ [ZMOD (2 ^ 64 : ℤ)]
    have h1 : (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64 ≡
        (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ) [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ paramInt L 184 .w64 * (cz : ℤ) [ZMOD 2 ^ 64] := (hts_mod _).mul (hts_mod _)
        _ ≡ signedBits .w64 (paramInt L 184 .w64) * (cz : ℤ) [ZMOD 2 ^ 64] := (hsb_mod _).symm.mul_right _
        _ = (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64) := by ring
    have h2 : (paramInt L 176 .w64 * (q : ℤ) +
          (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64 ≡
        (q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ paramInt L 176 .w64 * (q : ℤ) +
            (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64 [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ signedBits .w64 (paramInt L 176 .w64) * (q : ℤ) +
            (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64) [ZMOD 2 ^ 64] := ((hsb_mod _).symm.mul_right _).add h1
        _ = _ := by ring
    have h3 : (toSigned .w64 ((paramInt L 176 .w64 * (q : ℤ) +
          (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64) +
          toSigned .w64 (rem : ℤ)) % 2 ^ 64 ≡
        (rem : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ toSigned .w64 ((paramInt L 176 .w64 * (q : ℤ) +
            (toSigned .w64 (paramInt L 184 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64) +
            toSigned .w64 (rem : ℤ) [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ ((q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
            (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64)) + (rem : ℤ) [ZMOD 2 ^ 64] :=
              ((hts_mod _).trans h2).add (hts_mod _)
        _ = _ := by ring
    exact (hts_mod _).add ((hts_mod _).trans ((hmod_self _).trans (h3.mul_right 4)))
  have ho_ev : oAddrTerm.eval env = some ((paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
      (col : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2) % 2 ^ 64) := by
    have hmulB : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64)) cz64Term).eval env =
        some ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) := by
      rw [eval_app2 (eval_var hp144) hcz64_ev]
      simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]
    have haddBC : (SymTerm.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64)) cz64Term)
        (.app1 (.cvt false .w32 false .w64 .w64) colTerm)).eval env =
        some ((toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
          toSigned .w64 (col : ℤ)) % 2 ^ 64) := by
      rw [eval_app2 hmulB hcvt_col]
      simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]
    have hmadQ : (SymTerm.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
        (.app1 (.cvt false .w32 false .w64 .w64) qSelTerm)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64)) cz64Term)
          (.app1 (.cvt false .w32 false .w64 .w64) colTerm))).eval env =
        some ((paramInt L 136 .w64 * (q : ℤ) +
          (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
            toSigned .w64 (col : ℤ)) % 2 ^ 64) % 2 ^ 64) := by
      rw [eval_app3 (eval_var hp136) hcvt_qSel haddBC]
      simp [Fn3.eval, Width.bits]
    have hmadR : (SymTerm.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
        (.app1 (.cvt true .w32 true .w64 .w64) remTerm)
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
          (.app1 (.cvt false .w32 false .w64 .w64) qSelTerm)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64)) cz64Term)
            (.app1 (.cvt false .w32 false .w64 .w64) colTerm)))).eval env =
        some ((paramInt L 128 .w64 * (rem : ℤ) +
          (paramInt L 136 .w64 * (q : ℤ) +
            (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
              toSigned .w64 (col : ℤ)) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64) := by
      rw [eval_app3 (eval_var hp128) hcvt_rem hmadQ]
      simp [Fn3.eval, Width.bits]
    have hshl : (SymTerm.app2 (.shl ⟨.b, .w64⟩)
        (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 128 .w64))
          (.app1 (.cvt true .w32 true .w64 .w64) remTerm)
          (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 136 .w64))
            (.app1 (.cvt false .w32 false .w64 .w64) qSelTerm)
            (.app2 (.ibin .add ⟨.s, .w64⟩)
              (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64)) cz64Term)
              (.app1 (.cvt false .w32 false .w64 .w64) colTerm)))) (.const 1)).eval env =
        some (((paramInt L 128 .w64 * (rem : ℤ) +
          (paramInt L 136 .w64 * (q : ℤ) +
            (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
              toSigned .w64 (col : ℤ)) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 * 2) % 2 ^ 64) := by
      rw [eval_app2 hmadR rfl]
      simp [Fn2.eval, ITy.read, Width.bits]
    unfold oAddrTerm
    rw [eval_app2 (eval_var hp104) hshl]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    change _ ≡ _ [ZMOD (2 ^ 64 : ℤ)]
    have h1 : (toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64 ≡
        (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ) [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ paramInt L 144 .w64 * (cz : ℤ) [ZMOD 2 ^ 64] := (hts_mod _).mul (hts_mod _)
        _ ≡ signedBits .w64 (paramInt L 144 .w64) * (cz : ℤ) [ZMOD 2 ^ 64] := (hsb_mod _).symm.mul_right _
        _ = (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64) := by ring
    have h2 : (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
          toSigned .w64 (col : ℤ)) % 2 ^ 64 ≡
        (col : ℤ) + (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
            toSigned .w64 (col : ℤ) [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64) + (col : ℤ) [ZMOD 2 ^ 64] :=
              ((hts_mod _).trans h1).add (hts_mod _)
        _ = _ := by ring
    have h3 : (paramInt L 136 .w64 * (q : ℤ) +
          (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
            toSigned .w64 (col : ℤ)) % 2 ^ 64) % 2 ^ 64 ≡
        (col : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ paramInt L 136 .w64 * (q : ℤ) +
            (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
              toSigned .w64 (col : ℤ)) % 2 ^ 64 [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ signedBits .w64 (paramInt L 136 .w64) * (q : ℤ) +
            ((col : ℤ) + (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64)) [ZMOD 2 ^ 64] :=
              ((hsb_mod _).symm.mul_right _).add h2
        _ = _ := by ring
    have h4 : (paramInt L 128 .w64 * (rem : ℤ) +
          (paramInt L 136 .w64 * (q : ℤ) +
            (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
              toSigned .w64 (col : ℤ)) % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 ≡
        (rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
          (col : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ paramInt L 128 .w64 * (rem : ℤ) +
            (paramInt L 136 .w64 * (q : ℤ) +
              (toSigned .w64 ((toSigned .w64 (paramInt L 144 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) +
                toSigned .w64 (col : ℤ)) % 2 ^ 64) % 2 ^ 64 [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ signedBits .w64 (paramInt L 128 .w64) * (rem : ℤ) +
            ((col : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
              (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64)) [ZMOD 2 ^ 64] :=
              ((hsb_mod _).symm.mul_right _).add h3
        _ = _ := by ring
    exact (hts_mod _).add ((hts_mod _).trans ((hmod_self _).trans (h4.mul_right 2)))
  exact ⟨hS1, hq_lt16, hrem_ltS, hcol_lt, hlse_ev, ho_ev⟩

/-! ## 4. End-to-End Concrete `SGridStep*` Global Frame & Footprint Soundness -/

/-- End-to-end concrete multi-CTA `SGridStep*` frame and global-write footprint soundness theorem
for FlashAttention-4 `FlashAttentionForwardCombine` (`sm100`, `sm100_7d5b8641a8`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 256 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 256}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputSpanOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨_, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have hgz₀ : L.nctaid.z = sz₀.B := extract_nctaid_z hpre₀
  have hchk := checkFp_eq
  unfold fpRes at hchk
  dsimp only at hchk
  cases hpre_eq : fpExecPrefix (stmtAsyncDsts body) [] [] body with
  | mk rPre rest1 =>
    rcases rest1 with ⟨ts, stop, rest⟩
    rw [hpre_eq] at hchk
    dsimp only at hchk
    cases hst : stop with
    | false => rw [hst] at hchk; simp [checkFp] at hchk
    | true =>
      rw [hst] at hchk
      cases hfp : fpExecStmt (stmtAsyncDsts body) [] rPre [] rest with
      | none => rw [hfp] at hchk; simp [checkFp] at hchk
      | some out =>
        rw [hfp] at hchk
        simp only [checkFp, Bool.and_eq_true, List.isEmpty_iff] at hchk
        obtain ⟨⟨hshfl_chk, hloops_nil⟩, hops_chk⟩ := hchk
        have hts_eq := eq_of_checkShfl hshfl_chk
        subst hts_eq
        let envFn : Fin L.nctaid.size → Fin 256 → Var → Option ℤ := fun c tid => fun
          | .sreg .ctaidX => some ((L.nctaid.pos c.val).x : ℤ)
          | .sreg .ctaidY => some ((L.nctaid.pos c.val).y : ℤ)
          | .sreg .ctaidZ => some ((L.nctaid.pos c.val).z : ℤ)
          | .sreg .tidX => some (tid.val : ℤ)
          | .param 8 .w32 => some (paramInt L 8 .w32)
          | .param 16 .w32 => some (paramInt L 16 .w32)
          | .param 104 .w64 => some (paramInt L 104 .w64)
          | .param 128 .w64 => some (paramInt L 128 .w64)
          | .param 136 .w64 => some (paramInt L 136 .w64)
          | .param 144 .w64 => some (paramInt L 144 .w64)
          | .param 152 .w64 => some (paramInt L 152 .w64)
          | .param 176 .w64 => some (paramInt L 176 .w64)
          | .param 184 .w64 => some (paramInt L 184 .w64)
          | .param 192 .w32 => some (paramInt L 192 .w32)
          | .param 196 .w32 => some (paramInt L 196 .w32)
          | .param 200 .w8 => some (paramInt L 200 .w8)
          | .param 201 .w8 => some (paramInt L 201 .w8)
          | _ => none
        have hmain := sgrid_footprint_of_fpExec_shfl_noPairStraddle
          (body := body) (hints := []) (rPre := rPre) (ts := [.unknown]) (stop := true)
          (rest := rest) (out := out) (L := L) (regs := regs) (M₀ := M₀)
          (AW := OutputSpanOf L M₀) (AR := fun _ _ => True)
          (hst ▸ hpre_eq) hfp envFn ?_ ?_ hm8 ?_ hsteps
        · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
          change g.global.rd a = M₀.rd a
          have hfar_aw : ∀ b w, OutputSpanOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w ⟨hw32, hcells⟩
            subst hw32
            rcases hcells sz₀ s₀ i₀ hpre₀ with hc32 | ⟨hc0, hc2⟩
            · have h0 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl hc32)
              simp only [Width.bytes] at h0 ⊢; dsimp only [Addr] at *; omega
            · have h0 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) .w16 (Or.inl hc0)
              have h2 := hfar_mem sz₀ s₀ i₀ hpre₀ ((b + 2 : ℕ) : ℤ) .w16 (Or.inl hc2)
              simp only [Width.bytes] at h0 h2 ⊢; dsimp only [Addr] at *; omega
          exact hmain.1 a hfar_aw (hNoPair a hfar_mem)
        · intro c tid
          let cx : ℕ := (L.nctaid.pos c.val).x
          let cy : ℕ := (L.nctaid.pos c.val).y
          let cz : ℕ := (L.nctaid.pos c.val).z
          let tx : ℕ := tid.val
          have ⟨hcx_lt, hcy_lt, hcz_lt⟩ := dim3_pos_lt c.isLt
          have htx_lt : tx < 256 := tid.isLt
          have hBpos₀ : 0 < sz₀.B := by omega
          have F₀ := extract_concrete_pre hBpos₀ hL hpre₀
          have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
          have hcta_ntid : (L.cta c.val).ntid = some ⟨256, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size, F₀.hntid]
          have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcx_lt32 : cx < 2 ^ 32 := by have := F₀.hgx; have := F₀.hSH_lt; omega
          have hcy_lt32 : cy < 2 ^ 32 := by have := F₀.hgy; omega
          have hcz_lt32 : cz < 2 ^ 32 := by have := F₀.hgz; have := F₀.hB_lt; omega
          have hEnvOk : FpEnvOk (L.cta c.val) tid.val (envFn c tid) := {
            noInit := fun _ _ => rfl
            sreg32 := fun sr _ v hv z hz => by
              cases sr <;> simp [envFn] at hz
              · subst hz
                simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                  Dim3.size] at hv
                rw [Nat.mod_eq_of_lt htx_lt] at hv
                subst hv; exact ⟨rfl, by omega⟩
              · subst hz
                simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                  Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                subst hv; exact ⟨rfl, by omega⟩
              · subst hz
                simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                  Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                subst hv; exact ⟨rfl, by omega⟩
              · subst hz
                simp [Launch.sreg, hcta_ctaid, hcta_cluster, Launch.rankOf, Launch.clustered,
                  Dim3.size, show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                subst hv; exact ⟨rfl, by omega⟩
            sreg64 := fun sr hw _ _ _ hz => by
              cases sr <;> simp [envFn, SReg.width] at hw hz
            param := fun off w v hv z hz => by
              rw [hcta_param] at hv
              change MemRead.load L.param off w = some v at hv
              cases w <;> simp [envFn] at hz
              · -- w8: 200, 201
                by_cases h200 : off = 200
                · subst h200; simp at hz; subst hz
                  rw [F₀.hload_200] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h200_0 F₀.h200_8],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.h200_0, F₀.h200_8⟩⟩
                · by_cases h201 : off = 201
                  · subst h201; simp at hz; subst hz
                    rw [F₀.hload_201] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h201_0 F₀.h201_8],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.h201_0, F₀.h201_8⟩⟩
                  · simp [h200, h201] at hz
              · -- w32: 8, 16, 192, 196
                by_cases h8 : off = 8
                · subst h8; simp at hz; subst hz
                  rw [F₀.hload_8] at hv; injection hv with hv; subst hv
                  have h8e := F₀.h8_eq; have hSH := F₀.hSH_lt
                  have hmod : (F₀.S : ℤ) % (2 ^ 32 : ℤ) = (F₀.S : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                  refine ⟨by simp [Val.bits?, Width.bits, h8e, hmod], by simp [Val.Fits, Width.bits]; omega⟩
                · by_cases h16 : off = 16
                  · subst h16; simp at hz; subst hz
                    rw [F₀.hload_16] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, F₀.h16_eq], by simp [Val.Fits, Width.bits, F₀.h16_eq]⟩
                  · by_cases h192 : off = 192
                    · subst h192; simp at hz; subst hz
                      rw [F₀.hload_192] at hv; injection hv with hv; subst hv
                      have h192e := F₀.h192_eq; have hSH := F₀.hSH_lt
                      have hmod : (F₀.S : ℤ) % (2 ^ 32 : ℤ) = (F₀.S : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
                      refine ⟨by simp [Val.bits?, Width.bits, h192e, hmod], by simp [Val.Fits, Width.bits]; omega⟩
                    · by_cases h196 : off = 196
                      · subst h196; simp at hz; subst hz
                        rw [F₀.hload_196] at hv; injection hv with hv; subst hv
                        refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h196_0 F₀.h196_32],
                          by simp [Val.Fits, Width.bits]; exact ⟨F₀.h196_0, F₀.h196_32⟩⟩
                      · simp [h8, h16, h192, h196] at hz
              · -- w64: 104, 128, 136, 144, 152, 176, 184
                by_cases h104 : off = 104
                · subst h104; simp at hz; subst hz
                  rw [F₀.hload_104] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h104_0 F₀.h104_64],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.h104_0, F₀.h104_64⟩⟩
                · by_cases h128 : off = 128
                  · subst h128; simp at hz; subst hz
                    rw [F₀.hload_128] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h128_0 F₀.h128_64],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.h128_0, F₀.h128_64⟩⟩
                  · by_cases h136 : off = 136
                    · subst h136; simp at hz; subst hz
                      rw [F₀.hload_136] at hv; injection hv with hv; subst hv
                      refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h136_0 F₀.h136_64],
                        by simp [Val.Fits, Width.bits]; exact ⟨F₀.h136_0, F₀.h136_64⟩⟩
                    · by_cases h144 : off = 144
                      · subst h144; simp at hz; subst hz
                        rw [F₀.hload_144] at hv; injection hv with hv; subst hv
                        refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h144_0 F₀.h144_64],
                          by simp [Val.Fits, Width.bits]; exact ⟨F₀.h144_0, F₀.h144_64⟩⟩
                      · by_cases h152 : off = 152
                        · subst h152; simp at hz; subst hz
                          rw [F₀.hload_152] at hv; injection hv with hv; subst hv
                          refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h152_0 F₀.h152_64],
                            by simp [Val.Fits, Width.bits]; exact ⟨F₀.h152_0, F₀.h152_64⟩⟩
                        · by_cases h176 : off = 176
                          · subst h176; simp at hz; subst hz
                            rw [F₀.hload_176] at hv; injection hv with hv; subst hv
                            refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h176_0 F₀.h176_64],
                              by simp [Val.Fits, Width.bits]; exact ⟨F₀.h176_0, F₀.h176_64⟩⟩
                          · by_cases h184 : off = 184
                            · subst h184; simp at hz; subst hz
                              rw [F₀.hload_184] at hv; injection hv with hv; subst hv
                              refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h184_0 F₀.h184_64],
                                by simp [Val.Fits, Width.bits]; exact ⟨F₀.h184_0, F₀.h184_64⟩⟩
                            · simp [h104, h128, h136, h144, h152, h176, h184] at hz
          }
          refine ⟨hEnvOk, ?_, fun vc hvc => by rw [hloops_nil] at hvc; cases hvc⟩
          intro op hop
          have ⟨hS1, hq_lt16, hrem_ltS, hcol_lt, hlse_ev, ho_ev⟩ :=
            eval_addrs F₀ hcx_lt hcy_lt hcz_lt htx_lt (envFn c tid)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          set rowIdx : ℕ := cx * 8 + tx / 32
          set q : ℕ := rowIdx / F₀.S
          set rem : ℕ := rowIdx % F₀.S
          set col : ℕ := (tx % 32) * 4
          have hcz_ltB₀ : cz < sz₀.B := F₀.hgz ▸ hcz_lt
          rcases mem_of_checkOps hops_chk op hop with ⟨site, pc, rfl⟩ | ⟨site, pc, rfl⟩
          · -- Op 0: `mLSE[cz, q, rem]` (`.w32`, `cnt = 1`)
            intro _
            let lseAddr : ℤ := paramInt L 152 .w64 + ((rem : ℤ) +
              (q : ℤ) * signedBits .w64 (paramInt L 176 .w64) +
              (cz : ℤ) * signedBits .w64 (paramInt L 184 .w64)) * 4
            have hcell₀ := mLSE_outputCell (M₀ := M₀) F₀ hcz_ltB₀ (F₀.hH_eq.symm ▸ hq_lt16)
              (by rw [F₀.hseq_eq]; exact hrem_ltS)
            obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
            have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
            have hbounds := hvm.2 view hview fl hfl e lseAddr target .w32 hev htw
            have hlo : 0 ≤ lseAddr := hbounds.1
            have hhi : lseAddr < 2 ^ 64 := by have := hbounds.2; simp only [Width.bytes] at this; omega
            rw [Int.emod_eq_of_lt hlo hhi] at hlse_ev
            refine ⟨by decide, lseAddr, hlse_ev, ?_⟩
            intro j hj
            have hj0 : j = 0 := by omega
            subst hj0
            simp only [Nat.zero_mul, add_zero]
            refine ⟨rfl, fun sz' s' i' hpre' => Or.inl ?_⟩
            have hgz' : L.nctaid.z = sz'.B := extract_nctaid_z hpre'
            have hBpos' : 0 < sz'.B := by omega
            have F' := extract_concrete_pre hBpos' hL hpre'
            have hSeq : F'.S = F₀.S := Int.ofNat.inj (F'.h8_eq.symm.trans F₀.h8_eq)
            have htoNat : (lseAddr.toNat : ℤ) = lseAddr := Int.toNat_of_nonneg hlo
            rw [htoNat]
            exact mLSE_outputCell F' (hgz' ▸ hcz_lt) (F'.hH_eq.symm ▸ hq_lt16)
              (by rw [F'.hseq_eq, hSeq]; exact hrem_ltS)
          · -- Op 1: `mO[cz, rem, q, col..col+3]` (`.w32`, `cnt = 2`)
            intro _
            let oAddr : ℤ := paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
              (col : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
              (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2
            have hcell₀ := mO_outputCell (M₀ := M₀) F₀ hcz_ltB₀
              (by rw [F₀.hseq_eq]; exact hrem_ltS) (F₀.hH_eq.symm ▸ hq_lt16) (F₀.hDv_eq.symm ▸ (by omega : col < 128))
            obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hcell₀
            have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
            have hbounds := hvm.2 view hview fl hfl e oAddr target .w16 hev htw
            have hlo : 0 ≤ oAddr := hbounds.1
            have hhi : oAddr < 2 ^ 64 := by have := hbounds.2; simp only [Width.bytes] at this; omega
            rw [Int.emod_eq_of_lt hlo hhi] at ho_ev
            refine ⟨by decide, oAddr, ho_ev, ?_⟩
            intro j hj
            refine ⟨rfl, fun sz' s' i' hpre' => Or.inr ?_⟩
            have hgz' : L.nctaid.z = sz'.B := extract_nctaid_z hpre'
            have hBpos' : 0 < sz'.B := by omega
            have F' := extract_concrete_pre hBpos' hL hpre'
            have hSeq : F'.S = F₀.S := Int.ofNat.inj (F'.h8_eq.symm.trans F₀.h8_eq)
            have htoNat : (oAddr.toNat : ℤ) = oAddr := Int.toNat_of_nonneg hlo
            have haddr_j0 : ((oAddr.toNat + j * Width.w32.bytes : ℕ) : ℤ) =
                paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
                  ((col + 2 * j : ℕ) : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
                  (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2 := by
              simp only [Width.bytes]; push_cast; rw [htoNat]; dsimp [oAddr]; ring
            have haddr_j1 : ((oAddr.toNat + j * Width.w32.bytes + 2 : ℕ) : ℤ) =
                paramInt L 104 .w64 + ((rem : ℤ) * signedBits .w64 (paramInt L 128 .w64) +
                  ((col + 2 * j + 1 : ℕ) : ℤ) + (q : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
                  (cz : ℤ) * signedBits .w64 (paramInt L 144 .w64)) * 2 := by
              simp only [Width.bytes]; push_cast; rw [htoNat]; dsimp [oAddr]; ring
            rw [haddr_j0, haddr_j1]
            exact ⟨mO_outputCell F' (hgz' ▸ hcz_lt) (by rw [F'.hseq_eq, hSeq]; exact hrem_ltS)
                     (F'.hH_eq.symm ▸ hq_lt16) (F'.hDv_eq.symm ▸ by omega),
                   mO_outputCell F' (hgz' ▸ hcz_lt) (by rw [F'.hseq_eq, hSeq]; exact hrem_ltS)
                     (F'.hH_eq.symm ▸ hq_lt16) (F'.hDv_eq.symm ▸ by omega)⟩
        · -- Prefix `shfl.sync.idx`: `ts = [.unknown]`
          intro c i j _ t ht
          simp only [List.mem_singleton] at ht
          subst ht; rfl
        · -- Witness address `2^64 + 16` outside all 64-bit output cells
          refine ⟨2 ^ 64 + 16, ?_, ?_⟩
          · intro b w ⟨hw32, hcells⟩
            subst hw32
            rcases hcells sz₀ s₀ i₀ hpre₀ with hc32 | ⟨_, hc2⟩
            · obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hc32
              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
              have hlt := hvm.2 view hview fl hfl e (b : ℤ) target .w32 hev htw
              left
              have hle : (b : Nat) + 4 ≤ 2 ^ 64 := by
                have h2 := hlt.2; simp only [Width.bytes] at h2; dsimp only [Addr] at *; omega
              exact Nat.le_trans hle (by decide)
            · obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hc2
              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
              have hlt := hvm.2 view hview fl hfl e ((b + 2 : ℕ) : ℤ) target .w16 hev htw
              left
              have hle : (b : Nat) + 4 ≤ 2 ^ 64 := by
                have h2 := hlt.2; simp only [Width.bytes] at h2; dsimp only [Addr] at *; omega
              exact Nat.le_trans hle (by decide)
          · intro b w d ⟨hw32, hcells⟩ _ _ _
            subst hw32
            rcases hcells sz₀ s₀ i₀ hpre₀ with hc32 | ⟨_, hc2⟩
            · obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hc32
              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
              have hlt := hvm.2 view hview fl hfl e (b : ℤ) target .w32 hev htw
              have hle : (b : Nat) + 4 ≤ 2 ^ 64 := by
                have h2 := hlt.2; simp only [Width.bytes] at h2; dsimp only [Addr] at *; omega
              exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hle (by decide))
            · obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hc2
              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
              have hlt := hvm.2 view hview fl hfl e ((b + 2 : ℕ) : ℤ) target .w16 hev htw
              have hle : (b : Nat) + 4 ≤ 2 ^ 64 := by
                have h2 := hlt.2; simp only [Width.bytes] at h2; dsimp only [Addr] at *; omega
              exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hle (by decide))

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_fwd_co.sm100_7d5b8641a8.Concrete
