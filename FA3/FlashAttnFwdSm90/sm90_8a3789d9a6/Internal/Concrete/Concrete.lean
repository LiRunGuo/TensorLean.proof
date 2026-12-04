import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_fwd_hdim128_e4m3_sm90.sm90.flash_fwd_hdim128_e4m3_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnFwdSm90` (`8a3789d9a6`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX of
`FlashAttnFwdSm90` (head_dim=128, e4m3/bf16, `TileShape_MNK=(128,224,128)`, `StaticPersistentTileScheduler<false>`)
directly via `sgrid_footprint_of_fpExecExt_noPairStraddle` to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

covering all producer TMA loads (`site = 2988`, subloop `3145`), all 15 warp-uniform `shfl.sync.idx`
broadcasts, both epilogue 5D TMA stores to `O` (`sites 2919, 2922`, tmap `1984`), and both scalar
`st.global` writes to `LSE` (`sites 2897, 2902`) across the persistent tile scheduler loop (`site = 285`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.StmtElab
open PtxSem.Symbolic.Reconstruct.FootprintCert
open PtxSem.Symbolic.Reconstruct.FootprintCertT
open PtxSem.Symbolic.Reconstruct.FootprintCertExt
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_fwd_kernel_sm90 (FlashAttnFwdSm90_spec)

namespace FA_3.FlashAttnFwdSm90.«8a3789d9a6».Concrete

/-! ## 1. Compiled PTX, Symbolic Execution Certificate, and Structural Matchers -/

private def ptx : String :=
  include_str "../../kernel.ptx"

private def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnFwdSm90INS1_25CollectiveMainloopFwdSm90ILi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi128EEENS7_ILi224EEESA_EEELi128ENS_12float_e4m3_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELb0EEENS1_21CollectiveEpilogueFwdINS6_IJSA_SA_SB_EEES9_NS_10bfloat16_tESF_Li256ELb0ELb0ELb0ELb1EEENS1_29StaticPersistentTileSchedulerILb0EEEEEEEEEvNT_6ParamsE"

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def tileTerm : SymTerm :=
  .app2 (.ibin .add { basic := .s, width := .w32 })
    (.var (.sreg .ctaidX))
    (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 2)) (.var (.sreg .nctaidX)))

private def loopHints : List FpLoopHintExt :=
  [{ site := 2988, iterVar := 0, invModified := [] },
   { site := 3145, iterVar := 1, invModified := [] },
   { site := 285, iterVar := 2, invModified := [((3, 8920), tileTerm)] }]

private def shflSites : List Nat :=
  [11, 31, 42, 48, 54, 77, 103, 109, 115, 136, 142, 148, 174, 180, 186]

private def isTidSub128 : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.sreg .tidX)) (.const 4294967168) => true
  | _ => false

private def isTidDiv128Bias : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) u1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) u2 (.const 31))
        (.const 25)) => isTidSub128 u1 && isTidSub128 u2
  | _ => false

private def isTidMod128 : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) u
      (.app2 (.ibin .and { basic := .b, width := .w32 }) b (.const 4294967168)) =>
    isTidSub128 u && isTidDiv128Bias b
  | _ => false

private def isTidMod128Div4Bias : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) m1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) m2 (.const 31))
        (.const 30)) => isTidMod128 m1 && isTidMod128 m2
  | _ => false

private def isTidMod128Div4 : SymTerm → Bool
  | .app2 (.shr { basic := .s, width := .w32 }) b (.const 2) => isTidMod128Div4Bias b
  | _ => false

private def isRowPart0 : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) q1
      (.app2 (.ibin .and { basic := .b, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) q2
          (.app2 (.shr { basic := .u, width := .w32 })
            (.app2 (.shr { basic := .s, width := .w32 }) q3 (.const 31))
            (.const 29)))
        (.const 4294967288)) =>
    isTidMod128Div4 q1 && isTidMod128Div4 q2 && (isTidMod128Div4 q3 || isTidMod128Div4Bias q3)
  | _ => false

private def isRowPart1 : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 })
      (.app2 (.shr { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) m1
          (.app2 (.shr { basic := .u, width := .w32 })
            (.app2 (.shr { basic := .s, width := .w32 }) m2 (.const 31))
            (.const 27)))
        (.const 5))
      (.const 4) => isTidMod128 m1 && isTidMod128 m2
  | _ => false

private def isRowPart2 : SymTerm → Bool
  | .app2 (.shl { basic := .b, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) b1 (.const 7))
        (.app2 (.ibin .and { basic := .b, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app2 (.shr { basic := .s, width := .w32 }) b2 (.const 7))
            (.app2 (.shr { basic := .u, width := .w32 }) b3 (.const 31)))
          (.const 67108862)))
      (.const 6) => isTidDiv128Bias b1 && isTidDiv128Bias b2 && isTidDiv128Bias b3
  | _ => false

private def isRowInTile : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) p0 p1) p2 =>
    isRowPart0 p0 && isRowPart1 p1 && isRowPart2 p2
  | _ => false

private def isTidColNe0 : SymTerm → Bool
  | .app2 (.setp .ne { basic := .s, width := .w32 })
      (.app2 (.ibin .and { basic := .b, width := .w32 }) m (.const 3)) (.const 0) => isTidMod128 m
  | _ => false

private def isTileTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 })
      (.var (.sreg .ctaidX))
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 2)) (.var (.sreg .nctaidX))) => true
  | _ => false

private def isDivM : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2280 .w32)) (.const 1))
      t1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) t2 (.var (.param 2284 .w32)))
        (.var (.param 2288 .w32))) => isTileTerm t1 && isTileTerm t2
  | _ => false

private def isMBlock : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) t
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 2280 .w32)) q) =>
    isTileTerm t && isDivM q
  | _ => false

private def isBidb : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2292 .w32)) (.const 1))
      q1
      (.app2 (.shr { basic := .u, width := .w32 })
        (.app2 (.ibin .mulHi { basic := .u, width := .w32 }) q2 (.var (.param 2296 .w32)))
        (.var (.param 2300 .w32))) => isDivM q1 && isDivM q2
  | _ => false

private def isBidh : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) q
      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.param 2292 .w32)) b) =>
    isDivM q && isBidb b
  | _ => false

private def isLseBase : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 1792 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.app2 (.ibin .add { basic := .s, width := .w64 })
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 1848 .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) bidb))
            (.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 1840 .w64))
              (.app1 (.cvt true .w32 true .w64 .w64) bidh)))
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .add { basic := .s, width := .w32 }) rowAddr
              (.app2 (.shl { basic := .b, width := .w32 }) mb (.const 7)))))
        (.const 2)) =>
    isBidb bidb && isBidh bidh && isMBlock mb && isRowInTile rowAddr
  | _ => false

private def checkL285Op : SymTmaOp → Bool
  | .store _ _ (.const 1984) cs _ => cs.length == 5
  | .memStore _ (pc0 :: _) addr .w32 1 =>
    match pc0 with
    | .app1 .pnot (.app2 (.pbin .or) tidCond
        (.app2 (.setp .ge { basic := .s, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 }) rowPc
            (.app2 (.shl { basic := .b, width := .w32 }) mb (.const 7)))
          (.var (.param 1608 .w32)))) =>
      isTidColNe0 tidCond && isRowInTile rowPc && isMBlock mb && isLseBase addr
    | .app1 .pnot (.app2 (.pbin .or) tidCond
        (.app2 (.setp .ge { basic := .s, width := .w32 })
          (.app2 (.ibin .add { basic := .s, width := .w32 })
            (.app2 (.ibin .add { basic := .s, width := .w32 }) rowPc
              (.app2 (.shl { basic := .b, width := .w32 }) mb (.const 7)))
            (.const 8))
          (.var (.param 1608 .w32)))) =>
      match addr with
      | .app2 (.ibin .add { basic := .b, width := .w64 }) base (.const 32) =>
        isTidColNe0 tidCond && isRowInTile rowPc && isMBlock mb && isLseBase base
      | _ => false
    | _ => false
  | _ => false

private def checkLoadOnly : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkShfl (vc : SymShflVC) : Bool :=
  if vc.phase == 1 then
    match vc.src with
    | .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7) => true
    | _ => false
  else
    match vc.src with
    | .app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 5) => true
    | _ => false

private def checkL2988 : SymLoopVCExt → Bool
  | .mk 2988 0 [] _ _ [] _ _ false ops [] [.mk 3145 1 [] _ _ [] _ _ false sops [] []] =>
    ops.all checkLoadOnly && sops.all checkLoadOnly
  | _ => false

private def checkL285 : SymLoopVCExt → Bool
  | .mk 285 2 []
      [.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.var (.param 2276 .w32))),
       .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
         (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0))]
      entryRegs [((3, 8920), tInv)] bodyRegs
      (.app2 (.setp .lt { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) tCond (.var (.sreg .nctaidX)))
        (.var (.param 2276 .w32)))
      false ops [] [] =>
    isTileTerm tInv && isTileTerm tCond &&
    (match entryRegs.get (.bits .w32) 8920 with | .var (.sreg .ctaidX) => true | _ => false) &&
    (match bodyRegs.get (.bits .w32) 8920 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) t (.var (.sreg .nctaidX)) => isTileTerm t
     | _ => false) &&
    ops.all checkL285Op
  | _ => false

private def checkOut : Bool :=
  match fpExecStmtExt adList loopHints [] [] shflSites FpTree.empty [] 0 body with
  | some out =>
    out.exited && out.ops.isEmpty && out.roLoads.isEmpty &&
    out.shfls.all checkShfl &&
    match out.loops with
    | [vc0, vc1] => checkL2988 vc0 && checkL285 vc1
    | _ => false
  | none => false

set_option maxHeartbeats 1600000 in
private theorem checkOut_eq : checkOut = true := by rfl

private theorem checkL2988_elim {vc : SymLoopVCExt} (h : checkL2988 vc = true) :
    ∃ epc1 er1 br1 c1 ops epc2 er2 br2 c2 sops,
      vc = .mk 2988 0 [] epc1 er1 [] br1 c1 false ops []
             [.mk 3145 1 [] epc2 er2 [] br2 c2 false sops [] []] ∧
      (∀ op ∈ ops, checkLoadOnly op = true) ∧
      (∀ op ∈ sops, checkLoadOnly op = true) := by
  unfold checkL2988 at h; split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, h.1, h.2⟩
  · cases h

private theorem checkL285_elim {vc : SymLoopVCExt} (h : checkL285 vc = true) :
    ∃ entryRegs tInv bodyRegs tCond ops,
      vc = .mk 285 2 []
             [.app1 .pnot (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.var (.param 2276 .w32))),
              .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
                (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0))]
             entryRegs [((3, 8920), tInv)] bodyRegs
             (.app2 (.setp .lt { basic := .s, width := .w32 })
               (.app2 (.ibin .add { basic := .s, width := .w32 }) tCond (.var (.sreg .nctaidX)))
               (.var (.param 2276 .w32)))
             false ops [] [] ∧
      isTileTerm tInv = true ∧ isTileTerm tCond = true ∧
      (match entryRegs.get (.bits .w32) 8920 with | .var (.sreg .ctaidX) => true | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 8920 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) t (.var (.sreg .nctaidX)) => isTileTerm t
       | _ => false) = true ∧
      (∀ op ∈ ops, checkL285Op op = true) := by
  unfold checkL285 at h; split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨_, _, _, _, _, rfl, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · cases h

/-! ## 2. 5D TMA Place Lemma, Launch Precondition Extraction, and Output Cell Bridges -/

private theorem place_fst_eq_5d {m : TensorMap} {d0 d1 d2 d3 d4 s1 s2 s3 s4 b0 b1 b2 b3 b4 : Nat}
    {x0 x1 x2 x3 x4 : Int} {src : Addr} {i : Nat} {a : Addr}
    (hdims : m.dims = [d0, d1, d2, d3, d4]) (hstr : m.strides = [s1, s2, s3, s4])
    (hbox : m.box = [b0, b1, b2, b3, b4])
    (hpl : (m.place [x0, x1, x2, x3, x4] src i).1 = some a) :
    0 ≤ x0 + (i % b0 : Nat) ∧ x0 + (i % b0 : Nat) < d0 ∧
    0 ≤ x1 + (i / b0 % b1 : Nat) ∧ x1 + (i / b0 % b1 : Nat) < d1 ∧
    0 ≤ x2 + (i / b0 / b1 % b2 : Nat) ∧ x2 + (i / b0 / b1 % b2 : Nat) < d2 ∧
    0 ≤ x3 + (i / b0 / b1 / b2 % b3 : Nat) ∧ x3 + (i / b0 / b1 / b2 % b3 : Nat) < d3 ∧
    0 ≤ x4 + (i / b0 / b1 / b2 / b3 % b4 : Nat) ∧ x4 + (i / b0 / b1 / b2 / b3 % b4 : Nat) < d4 ∧
    a = m.base + (x0 + (i % b0 : Nat)).toNat * m.elem.bytes +
        ((x1 + (i / b0 % b1 : Nat)).toNat * s1 +
         (x2 + (i / b0 / b1 % b2 : Nat)).toNat * s2 +
         (x3 + (i / b0 / b1 / b2 % b3 : Nat)).toNat * s3 +
         (x4 + (i / b0 / b1 / b2 / b3 % b4 : Nat)).toNat * s4) := by
  simp only [TensorMap.place, TensorMap.unflatten, TensorMap.gaddr?, hdims, hstr, hbox,
    List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, zero_add] at hpl
  split_ifs at hpl with hcond
  injection hpl with ha
  rcases hcond with ⟨_, ⟨h0l, h0h⟩, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩, ⟨h3l, h3h⟩, ⟨h4l, h4h⟩⟩
  exact ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, h4l, h4h, ha.symm⟩

section ConcreteProof

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

private theorem hp0_ne : params ≠ [] := by simp [params]
private abbrev ptxParam0 : Param := params.head hp0_ne
private theorem hp0_mem : ptxParam0 ∈ params := List.head_mem hp0_ne
private theorem hp0_find : params.find? (fun q => q.name == ptxParam0.name) = some ptxParam0 := by
  cases hp : params with | nil => exact absurd hp hp0_ne | cons p ps => simp [ptxParam0, hp, List.find?]
private theorem hp0_off : ptxParam0.offset = 0 := rfl

private theorem cuda_param_facts {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (nm : String) (off : Nat) (ty : SrcType) (w : Width)
    (hbind : binding nm = some (.param ptxParam0.name off ty))
    (hpw : ty.ptxWidth = some w) (hnotf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
    MemRead.intAt? L.param off w = some (paramInt L off w) ∧
    0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  have h := hC.2.2.2.2 nm _ off ty hbind ptxParam0 hp0_mem rfl
  cases ty with
  | float fmt => exact absurd rfl (hnotf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨z, hc, h0, hlt⟩ := h w hpw
    have hoff : ptxParam0.offset + off = off := Nat.zero_add off
    rw [hoff] at hc
    have hld : MemRead.load L.param off w = some (.int z) := by
      unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param off w = some z := by
      simp [MemRead.intAt?, hld]
    have hz : paramInt L off w = z := by
      simp [paramInt, Mem.intAt?, hint]
    rw [hz]
    exact ⟨hld, hint, h0, hlt⟩

private theorem eval_param_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {v : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true)))
    (hint : MemRead.intAt? L.param off .w32 = some v) :
    eval binding params L M₀ (.var name) = some (.int (signedBits .w32 v)) := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int, hint, Option.map_some, ite_true]

private theorem eval_param_u32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {v : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 false)))
    (hint : MemRead.intAt? L.param off .w32 = some v) :
    eval binding params L M₀ (.var name) = some (.int v) := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int, hint, Option.map_some, Bool.false_eq_true]

private theorem eval_param_ptr {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M₀ : μ} {name : String} {off : Nat} {ty : SrcType} {v : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.pointer ty)))
    (hint : MemRead.intAt? L.param off .w64 = some v) :
    eval binding params L M₀ (.var name) = some (.pointer v ty) := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Option.bind_eq_bind, Option.bind_some,
    Spec.Lowering.read_eq, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_pointer, hint, Option.map_some]

private theorem eval_get_param_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat} {v : ℤ}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w32 true)))
    (hint : MemRead.intAt? L.param off .w32 = some v) :
    eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      some (.int (signedBits .w32 v)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    hint, Option.map_some, ite_true]

private theorem eval_get_param_s64 {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M₀ : μ} {arr full : String} {k : ℤ} {off : Nat} {v : ℤ}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w64 true)))
    (hint : MemRead.intAt? L.param off .w64 = some v) :
    eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      some (.int (signedBits .w64 v)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    hint, Option.map_some, ite_true]

private theorem signedBits_w32_nonneg_lt {v : ℤ}
    (h0 : 0 ≤ v) (hlt : v < 2 ^ Width.w32.bits) (hnn : 0 ≤ signedBits .w32 v) :
    v < 2 ^ 31 ∧ signedBits .w32 v = v := by
  simp only [signedBits, Width.bits] at hnn hlt ⊢; split_ifs at hnn ⊢ <;> omega

private theorem eval_compile_int {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {v : ℤ}
    (hb : binding name = some (.compileTime v)) :
    (eval binding params L M₀ (.var name)).bind SrcValue.toInt = some v := by
  simp only [Spec.Lowering.eval, srcVar, hb, Option.bind_some, SrcValue.toInt]

private theorem eval_get_compile {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k v : ℤ}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.compileTime v)) :
    eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) = some (.int v) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  rw [Spec.Lowering.eval, hfull, his]; simp [srcVar, hb]

private theorem eval_tmap_dim {L : Launch 𝕜} {M₀ : Mem 𝕜} {full : String} {idx : Nat} {k : ℤ} {m : TensorMap}
    (hm : L.tmaps 1984 = some m)
    (hfull : (Layout.Expr.get (Layout.Expr.var "epilogue.tma_store_O.dim") (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name 1984 (.dim idx) (.int .w32 false))) :
    eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.dim").get (Layout.Expr.lit k)) =
      (m.dims[idx]?).map (fun x : ℕ => SrcValue.int (x : ℤ)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.dim").get (Layout.Expr.lit k)) =
      srcVar binding params L full := by simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, ite_true]
  cases m.dims[idx]? <;> rfl

private theorem eval_tmap_stride {L : Launch 𝕜} {M₀ : Mem 𝕜} {full : String} {idx : Nat} {k : ℤ} {m : TensorMap}
    (hm : L.tmaps 1984 = some m)
    (hfull : (Layout.Expr.get (Layout.Expr.var "epilogue.tma_store_O.stride") (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name 1984 (.stride idx 2) (.int .w64 true))) :
    eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.stride").get (Layout.Expr.lit k)) =
      (m.strides[idx]?).map (fun x : ℕ => SrcValue.int ((x / 2 : ℕ) : ℤ)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var "epilogue.tma_store_O.stride").get (Layout.Expr.lit k)) =
      srcVar binding params L full := by simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, ite_true]
  cases m.strides[idx]? <;> rfl

private theorem eval_param_ptr_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {ty : SrcType} {a : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.pointer ty)))
    (h : (eval binding params L M₀ (.var name)).bind SrcValue.toInt = some a) :
    MemRead.intAt? L.param off .w64 = some a := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_pointer] at h
  cases hc : MemRead.intAt? L.param off .w64 with
  | none => simp [hc] at h
  | some v => simp [hc, SrcValue.toInt] at h; subst h; rfl

private theorem eval_param_s32_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {a : ℤ}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true)))
    (h : (eval binding params L M₀ (.var name)).bind SrcValue.toInt = some a) :
    ∃ r, MemRead.intAt? L.param off .w32 = some r ∧ signedBits .w32 r = a := by
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth,
    Spec.Lowering.load_bind_decode_int, ite_true] at h
  cases hc : MemRead.intAt? L.param off .w32 with
  | none => simp [hc] at h
  | some r => simp [hc, SrcValue.toInt] at h; exact ⟨r, rfl, h⟩

private theorem eval_get_s32_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w32 true)))
    {a : ℤ} (h : (eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k))).bind SrcValue.toInt = some a) :
    ∃ r, MemRead.intAt? L.param off .w32 = some r ∧ signedBits .w32 r = a := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget] at h
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int] at h
  cases hc : MemRead.intAt? L.param off .w32 with
  | none => simp [hc] at h
  | some r => simp [hc, SrcValue.toInt] at h; exact ⟨r, rfl, h⟩

private theorem eval_get_s64_some {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w64 true)))
    {a : ℤ} (h : (eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k))).bind SrcValue.toInt = some a) :
    ∃ r, MemRead.intAt? L.param off .w64 = some r ∧ signedBits .w64 r = a := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget] at h
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int] at h
  cases hc : MemRead.intAt? L.param off .w64 with
  | none => simp [hc] at h
  | some r => simp [hc, SrcValue.toInt] at h; exact ⟨r, rfl, h⟩

private structure TMap5FactsW (L : Launch 𝕜) (elemW : Width) (off d0 d1 d2 d3 d4 : Nat)
    (m : TensorMap) (s0 s1 s2 s3 : Nat) : Prop where
  htmap : L.tmaps off = some m
  helem : m.elem = elemW
  hdims : m.dims = [d0, d1, d2, d3, d4]
  hbase : m.base < 2 ^ 64
  hstr  : m.strides = [s0, s1, s2, s3]
  hs0m  : s0 % 16 = 0
  hs0   : s0 < 2 ^ 40
  hs1m  : s1 % 16 = 0
  hs1   : s1 < 2 ^ 40
  hs2m  : s2 % 16 = 0
  hs2   : s2 < 2 ^ 40
  hs3m  : s3 % 16 = 0
  hs3   : s3 < 2 ^ 40

private theorem extract_tmap5W_of_box5 {L : Launch 𝕜} (hT : TmaMapsFit L)
    {elemW : Width} {off d0 d1 d2 d3 d4 : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m) (helem : m.elem = elemW) (hbox : m.box.length = 5)
    (hd0 : m.dims[0]? = some d0) (hd1 : m.dims[1]? = some d1)
    (hd2 : m.dims[2]? = some d2) (hd3 : m.dims[3]? = some d3) (hd4 : m.dims[4]? = some d4) :
    ∃ s0 s1 s2 s3, TMap5FactsW L elemW off d0 d1 d2 d3 d4 m s0 s1 s2 s3 := by
  have hmw := hT off m hm
  have hwf := hmw.1
  have hdlen : m.dims.length = 5 := by
    unfold TensorMap.wellFormed at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    omega
  have hdims : m.dims = [d0, d1, d2, d3, d4] := by
    cases hd : m.dims with
    | nil => simp [hd] at hdlen
    | cons a0 r1 =>
      cases r1 with
      | nil => simp [hd] at hdlen
      | cons a1 r2 =>
        cases r2 with
        | nil => simp [hd] at hdlen
        | cons a2 r3 =>
          cases r3 with
          | nil => simp [hd] at hdlen
          | cons a3 r4 =>
            cases r4 with
            | nil => simp [hd] at hdlen
            | cons a4 r5 =>
              cases r5 with
              | nil =>
                simp only [hd, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hd0 hd1 hd2 hd3 hd4
                rw [hd0, hd1, hd2, hd3, hd4]
              | cons _ _ => simp [hd] at hdlen
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
  rw [hdims] at hslen
  cases hs : m.strides with
  | nil => simp [hs] at hslen
  | cons s0 r1 =>
    cases r1 with
    | nil => simp [hs] at hslen
    | cons s1 r2 =>
      cases r2 with
      | nil => simp [hs] at hslen
      | cons s2 r3 =>
        cases r3 with
        | nil => simp [hs] at hslen
        | cons s3 r4 =>
          cases r4 with
          | nil =>
            have f0 := hsf s0 (by simp [hs])
            have f1 := hsf s1 (by simp [hs])
            have f2 := hsf s2 (by simp [hs])
            have f3 := hsf s3 (by simp [hs])
            exact ⟨s0, s1, s2, s3, ⟨hm, helem, hdims, hmw.2.1, hs, f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2⟩⟩
          | cons _ _ => simp [hs] at hslen

private theorem persistent_tile_decode {M H B idx : ℤ} (hM : 0 < M) (hH : 0 < H)
    (hidx0 : 0 ≤ idx) (hidx_lt : idx < M * H * B) :
    0 ≤ idx % M ∧ idx % M < M ∧
    0 ≤ idx / M % H ∧ idx / M % H < H ∧
    0 ≤ idx / M / H ∧ idx / M / H < B ∧
    (idx / M / H * H + idx / M % H) * M + idx % M = idx := by
  have hq0 : 0 ≤ idx / M := Int.ediv_nonneg hidx0 (by omega)
  have hq_lt : idx / M < H * B := by
    have h1 := Int.emod_add_mul_ediv idx M
    have h2 := Int.emod_nonneg idx (by omega : M ≠ 0)
    nlinarith
  have hb0 : 0 ≤ idx / M / H := Int.ediv_nonneg hq0 (by omega)
  have hb_lt : idx / M / H < B := by
    have h1 := Int.emod_add_mul_ediv (idx / M) H
    have h2 := Int.emod_nonneg (idx / M) (by omega : H ≠ 0)
    nlinarith
  have hre1 := Int.emod_add_mul_ediv idx M
  have hre2 := Int.emod_add_mul_ediv (idx / M) H
  refine ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hM,
    Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hH, hb0, hb_lt, ?_⟩
  nlinarith

private theorem fastDivmod_quotient_pure {d m s n : ℤ}
    (hd1 : 1 < d) (hs0 : 0 ≤ s)
    (hd_le : d ≤ 2 ^ (s.toNat + 1))
    (hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d)
    (hn0 : 0 ≤ n) (hn1 : n < 2 ^ 31) :
    (n * m / 2 ^ 32) / 2 ^ s.toNat = n / d := by
  set sn := s.toNat
  have hp32 : (0 : ℤ) < 2 ^ 32 := by positivity
  have hps : (0 : ℤ) < 2 ^ sn := by positivity
  have hp32s : (2 : ℤ) ^ 32 * 2 ^ sn = 2 ^ (32 + sn) := by rw [← pow_add]
  have hdiv_nest : (n * m / 2 ^ 32) / 2 ^ sn = n * m / 2 ^ (32 + sn) := by
    rw [Int.ediv_ediv_of_nonneg (by positivity), hp32s]
  rw [hdiv_nest]
  have hrem_m := Int.emod_add_mul_ediv (2 ^ (32 + sn) + d - 1) d
  have hrm0 := Int.emod_nonneg (2 ^ (32 + sn) + d - 1) (by omega : d ≠ 0)
  have hrm1 := Int.emod_lt_of_pos (2 ^ (32 + sn) + d - 1) (by omega : 0 < d)
  have hdm_lo : (2 : ℤ) ^ (32 + sn) ≤ d * m := by rw [hm_eq]; linarith
  have hdm_hi : d * m ≤ 2 ^ (32 + sn) + (d - 1) := by rw [hm_eq]; linarith
  have hm0 : 0 ≤ m := by nlinarith
  have hrem_n := Int.emod_add_mul_ediv n d
  have hrn0 := Int.emod_nonneg n (by omega : d ≠ 0)
  have hrn1 := Int.emod_lt_of_pos n (by omega : 0 < d)
  have hq0 : 0 ≤ n / d := Int.ediv_nonneg hn0 (by omega)
  have hlo : (n / d) * 2 ^ (32 + sn) ≤ n * m := by
    have h1 : (n / d) * 2 ^ (32 + sn) ≤ (n / d) * (d * m) :=
      mul_le_mul_of_nonneg_left hdm_lo hq0
    have h2 : (n / d) * (d * m) ≤ (d * (n / d) + n % d) * m := by nlinarith
    rw [show d * (n / d) + n % d = n by linarith] at h2
    linarith
  have hhi : n * m < (n / d + 1) * 2 ^ (32 + sn) := by
    have hp_split : (2 : ℤ) ^ 31 * 2 ^ (sn + 1) = 2 ^ (32 + sn) := by
      rw [← pow_add]; congr 1; omega
    have hnd : n * (d - 1) < 2 ^ (32 + sn) := by
      have h1 : n * (d - 1) ≤ n * (2 ^ (sn + 1) - 1) := mul_le_mul_of_nonneg_left (by omega) hn0
      have h2 : (1 : ℤ) ≤ 2 ^ (sn + 1) := by exact one_le_pow₀ (by norm_num)
      nlinarith
    have hmul : d * (n * m) < d * ((n / d + 1) * 2 ^ (32 + sn)) := by
      have h1 : d * (n * m) = n * (d * m) := by ring
      have h2 : n * (d * m) ≤ n * (2 ^ (32 + sn) + (d - 1)) := mul_le_mul_of_nonneg_left hdm_hi hn0
      have h3 : n * 2 ^ (32 + sn) = (n / d) * d * 2 ^ (32 + sn) + (n % d) * 2 ^ (32 + sn) := by
        have : n = (n / d) * d + n % d := by linarith
        conv_lhs => rw [this]
        rw [add_mul]
      have h4 : (n % d) * 2 ^ (32 + sn) ≤ (d - 1) * 2 ^ (32 + sn) :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hmul (by omega : (0 : ℤ) ≤ d)
  have hrem_res := Int.emod_add_mul_ediv (n * m) (2 ^ (32 + sn))
  have hrr0 := Int.emod_nonneg (n * m) (by positivity : (2 : ℤ) ^ (32 + sn) ≠ 0)
  have hrr1 := Int.emod_lt_of_pos (n * m) (by positivity : (0 : ℤ) < 2 ^ (32 + sn))
  nlinarith

private def EvalTrue (b : Binding) (ps : List Param) (L : Launch 𝕜) (M : Mem 𝕜)
    (e : Spec.Layout.Expr) : Prop :=
  ∃ z : ℤ, (eval b ps L M e).bind Spec.Lowering.SrcValue.toInt = some z ∧ z ≠ 0

private theorem evalTrue_of_eq_one {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e : Spec.Layout.Expr} (h : eval b ps L M e = some (.int 1)) : EvalTrue b ps L M e :=
  ⟨1, by simp [h, Spec.Lowering.SrcValue.toInt], one_ne_zero⟩

private theorem evalTrue_and {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} (h : EvalTrue b ps L M (.and e1 e2)) :
    EvalTrue b ps L M e1 ∧ EvalTrue b ps L M e2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval] at he
  cases h1 : eval b ps L M e1 with
  | none => simp [h1] at he
  | some v1 =>
    rw [h1] at he
    cases ht1 : v1.toInt with
    | none => simp [ht1] at he
    | some z1 =>
      simp only [Option.bind_eq_bind, Option.bind_some, ht1] at he
      by_cases h10 : z1 = 0
      · simp [h10, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz
      · simp only [h10, ite_false] at he
        cases h2 : eval b ps L M e2 with
        | none => simp [h2] at he
        | some v2 =>
          rw [h2] at he
          cases ht2 : v2.toInt with
          | none => simp [ht2] at he
          | some z2 =>
            simp only [Option.bind_eq_bind, Option.bind_some, ht2] at he
            by_cases h20 : z2 = 0
            · simp [h20, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz
            · exact ⟨⟨z1, by simp [h1, ht1], h10⟩, ⟨z2, by simp [h2, ht2], h20⟩⟩

private theorem evalTrue_eq_int {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} (h : EvalTrue b ps L M (.eq e1 e2)) :
    ∃ a : ℤ, (eval b ps L M e1).bind Spec.Lowering.SrcValue.toInt = some a ∧
      (eval b ps L M e2).bind Spec.Lowering.SrcValue.toInt = some a := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval, Spec.Lowering.intOp] at he
  cases h1 : eval b ps L M e1 with
  | none => simp [h1] at he
  | some v1 =>
    cases h2 : eval b ps L M e2 with
    | none => simp [h1, h2] at he
    | some v2 =>
      rw [h1, h2] at he
      cases ht1 : v1.toInt with
      | none => simp [ht1] at he
      | some a1 =>
        cases ht2 : v2.toInt with
        | none => simp [ht1, ht2] at he
        | some a2 =>
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, ht1, ht2] at he
          by_cases ha : a1 = a2
          · exact ⟨a1, by simp [h1, ht1], by simp [h2, ht2, ha]⟩
          · simp [ha, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz

private theorem evalTrue_le_of_ints {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} {a1 a2 : ℤ}
    (h1 : (eval b ps L M e1).bind Spec.Lowering.SrcValue.toInt = some a1)
    (h2 : (eval b ps L M e2).bind Spec.Lowering.SrcValue.toInt = some a2)
    (h : EvalTrue b ps L M (.le e1 e2)) : a1 ≤ a2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp] at he
  cases hv1 : eval b ps L M e1 with
  | none => simp [hv1] at h1
  | some v1 =>
    cases hv2 : eval b ps L M e2 with
    | none => simp [hv2] at h2
    | some v2 =>
      rw [hv1] at h1 he; rw [hv2] at h2 he
      simp only [Option.bind_some] at h1 h2
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, h1, h2] at he
      by_cases ha : a1 ≤ a2
      · exact ha
      · simp [ha, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz

private theorem evalTrue_lt_of_ints {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {e1 e2 : Spec.Layout.Expr} {a1 a2 : ℤ}
    (h1 : (eval b ps L M e1).bind Spec.Lowering.SrcValue.toInt = some a1)
    (h2 : (eval b ps L M e2).bind Spec.Lowering.SrcValue.toInt = some a2)
    (h : EvalTrue b ps L M (.lt e1 e2)) : a1 < a2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp] at he
  cases hv1 : eval b ps L M e1 with
  | none => simp [hv1] at h1
  | some v1 =>
    cases hv2 : eval b ps L M e2 with
    | none => simp [hv2] at h2
    | some v2 =>
      rw [hv1] at h1 he; rw [hv2] at h2 he
      simp only [Option.bind_some] at h1 h2
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, h1, h2] at he
      by_cases ha : a1 < a2
      · exact ha
      · simp [ha, Spec.Lowering.SrcValue.toInt] at he; exact absurd he.symm hz

private theorem evalTrue_ite_false {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {c e1 e2 : Spec.Layout.Expr}
    (hc : (eval b ps L M c).bind Spec.Lowering.SrcValue.toInt = some 0)
    (h : EvalTrue b ps L M (.ite c e1 e2)) : EvalTrue b ps L M e2 := by
  obtain ⟨z, he, hz⟩ := h
  dsimp only [Spec.Lowering.eval] at he
  cases h1 : eval b ps L M c with
  | none => simp [h1] at hc
  | some vc =>
    rw [h1] at hc he
    cases vc <;> simp [Spec.Lowering.SrcValue.toInt] at hc
    · subst hc
      simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ite_false] at he
      exact ⟨z, he, hz⟩
    · subst hc
      simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq, not_true_eq_false, ite_false] at he
      exact ⟨z, he, hz⟩

private theorem evalTrue_fastDivmod {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s)
    (h : EvalTrue b ps L M (Spec.Layout.Expr.fastDivmod (.var x))) :
    ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d := by
  intro n hn0 hn1 hd_pos
  by_cases hd1 : d = 1
  · simp [hd1]
  · simp only [hd1, ite_false]
    dsimp only [Spec.Layout.Expr.fastDivmod] at h
    have hvd : srcVar b ps L (x ++ ".divisor") = some (.int d) := hd
    have hvs : srcVar b ps L (x ++ ".shift_right") = some (.int s) := hs
    have hle0 : (eval b ps L M (.le (.var (x ++ ".divisor")) 1)).bind Spec.Lowering.SrcValue.toInt = some 0 := by
      have : ¬(d ≤ 1) := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        hvd, this, Spec.Lowering.SrcValue.toInt]
    have hbranch := evalTrue_ite_false hle0 h
    obtain ⟨hbounds, hmeq⟩ := evalTrue_and hbranch
    obtain ⟨_, hdle⟩ := evalTrue_and hbounds
    have hpow_s1 : (eval b ps L M (.pow 2 (.add (.var (x ++ ".shift_right")) 1))).bind
        Spec.Lowering.SrcValue.toInt = some (2 ^ (s.toNat + 1)) := by
      have hs1 : 0 ≤ s + 1 := by omega
      have hnat : (s + 1).toNat = s.toNat + 1 := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, hvs, hs1, hnat, Spec.Lowering.SrcValue.toInt]
    have hd_le_pow : d ≤ 2 ^ (s.toNat + 1) :=
      evalTrue_le_of_ints (by simp [hd, Spec.Lowering.SrcValue.toInt]) hpow_s1 hdle
    have hm_rhs : (eval b ps L M (.div (.sub (.add (.pow 2 (.add 32 (.var (x ++ ".shift_right"))))
        (.var (x ++ ".divisor"))) 1) (.var (x ++ ".divisor")))).bind Spec.Lowering.SrcValue.toInt =
        some ((2 ^ (32 + s.toNat) + d - 1) / d) := by
      have hs32 : 0 ≤ 32 + s := by omega
      have hnat : (32 + s).toNat = 32 + s.toNat := by omega
      have hdnz : d ≠ 0 := by omega
      have hnn : 0 ≤ (2 : ℤ) ^ (32 + s.toNat) + d - 1 := by
        have : (1 : ℤ) ≤ 2 ^ (32 + s.toNat) := one_le_pow₀ (by norm_num)
        omega
      have htdiv : (2 ^ (32 + s.toNat) + d - 1 : ℤ).tdiv d = (2 ^ (32 + s.toNat) + d - 1) / d :=
        Int.tdiv_eq_ediv_of_nonneg hnn
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
        hvs, hvd, hs32, hnat, hdnz, htdiv, Spec.Lowering.SrcValue.toInt]
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hmeq
    simp only [hm, Option.bind_some, Spec.Lowering.SrcValue.toInt, Option.some.injEq] at ha1
    rw [hm_rhs, Option.some.injEq] at ha2
    exact fastDivmod_quotient_pure (by omega) hs0 hd_le_pow (ha1.trans ha2.symm) hn0 hn1

private theorem eval_var_eq_zero_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {ty : SrcType}
    (hb : binding name = some (.param ptxParam0.name off (.pointer ty)))
    (h : EvalTrue binding params L M₀ (.eq (.var name) 0)) :
    MemRead.intAt? L.param off .w64 = some 0 := by
  obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int h
  simp only [Spec.Lowering.eval, Spec.Layout.Expr.ofNat_eq, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
  subst ha2; exact eval_param_ptr_some hb ha1

private theorem eval_int_of_or_real {L : Launch 𝕜} {M₀ : Mem 𝕜} {e : Layout.Expr} {z : ℤ} {P : ExtReal 𝕜 → Prop}
    (h : eval binding params L M₀ e = some (.int z) ∨ ∃ r : ExtReal 𝕜, eval binding params L M₀ e = some (.real r) ∧ P r)
    (hne : ∀ r : ExtReal 𝕜, eval binding params L M₀ e ≠ some (.real r)) :
    eval binding params L M₀ e = some (.int z) :=
  h.elim id (fun ⟨r, hr, _⟩ => absurd hr (hne r))

private theorem holds_et {L : Launch 𝕜} {M₀ : Mem 𝕜} {e : Layout.Expr} {P : ExtReal 𝕜 → Prop}
    (h : eval binding params L M₀ e = some (.int 1) ∨ ∃ r : ExtReal 𝕜, eval binding params L M₀ e = some (.real r) ∧ P r)
    (hne : ∀ r : ExtReal 𝕜, eval binding params L M₀ e ≠ some (.real r)) :
    EvalTrue binding params L M₀ e :=
  evalTrue_of_eq_one (eval_int_of_or_real h hne)

private theorem eval_ne_real_get_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {arr full : String} {k : ℤ} {off : Nat}
    (hfull : (Layout.Expr.get (Layout.Expr.var arr) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.param ptxParam0.name off (.int .w32 true))) :
    ∀ r : ExtReal 𝕜, eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) ≠ some (.real r) := by
  intro r
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var arr).get (Layout.Expr.lit k)) =
      srcVar binding params L full := by simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind, Option.bind_some,
    hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int]
  cases MemRead.intAt? L.param off .w32 <;> simp

private theorem eval_ne_real_param_s32 {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat}
    (hb : binding name = some (.param ptxParam0.name off (.int .w32 true))) :
    ∀ r : ExtReal 𝕜, eval binding params L M₀ (.var name) ≠ some (.real r) := by
  intro r
  have hnn : ¬((ptxParam0.offset : ℤ) + (off : ℤ) < 0) := by omega
  have htn : ((ptxParam0.offset : ℤ) + (off : ℤ)).toNat = off := by rw [hp0_off]; omega
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, Spec.Lowering.read_eq, Option.bind_eq_bind,
    Option.bind_some, hnn, ite_false, htn, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int]
  cases MemRead.intAt? L.param off .w32 <;> simp

private theorem eval_ne_real_and {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} (r : ExtReal 𝕜) :
    eval binding params L M₀ (.and a b) ≠ some (.real r) := by
  intro h; simp only [Spec.Lowering.eval] at h
  cases ha : eval binding params L M₀ a <;> simp [ha] at h
  rename_i va; cases va <;> simp [SrcValue.toInt] at h
  · split_ifs at h
    · simp at h
    · cases hb : eval binding params L M₀ b <;> simp [hb] at h
      rename_i vb; cases vb <;> simp [SrcValue.toInt] at h
  · split_ifs at h
    · simp at h
    · cases hb : eval binding params L M₀ b <;> simp [hb] at h
      rename_i vb; cases vb <;> simp [SrcValue.toInt] at h

private theorem eval_ne_real_eq {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} (r : ExtReal 𝕜) :
    eval binding params L M₀ (.eq a b) ≠ some (.real r) := by
  intro h; simp only [Spec.Lowering.eval, Spec.Lowering.intOp] at h
  cases ha : eval binding params L M₀ a <;> simp [ha] at h
  cases hb : eval binding params L M₀ b <;> simp [hb] at h
  rename_i va vb; cases va <;> cases vb <;> simp [SrcValue.toInt] at h

private theorem eval_ne_real_lt {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} (r : ExtReal 𝕜) :
    eval binding params L M₀ (.lt a b) ≠ some (.real r) := by
  intro h; simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp] at h
  cases ha : eval binding params L M₀ a with
  | none => simp [ha] at h
  | some va =>
    cases hb : eval binding params L M₀ b with
    | none => simp [ha, hb] at h
    | some vb =>
      rw [ha, hb] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h1 : va.toInt <;> cases h2 : vb.toInt <;> simp [h1, h2] at h
      all_goals (cases r1 : va.toReal? <;> simp [r1] at h; cases r2 : vb.toReal? <;> simp [r2] at h)

private theorem eval_ne_real_le {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} (r : ExtReal 𝕜) :
    eval binding params L M₀ (.le a b) ≠ some (.real r) := by
  intro h; simp only [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp] at h
  cases ha : eval binding params L M₀ a with
  | none => simp [ha] at h
  | some va =>
    cases hb : eval binding params L M₀ b with
    | none => simp [ha, hb] at h
    | some vb =>
      rw [ha, hb] at h; simp only [Option.bind_eq_bind, Option.bind_some] at h
      cases h1 : va.toInt <;> cases h2 : vb.toInt <;> simp [h1, h2] at h
      all_goals (cases r1 : va.toReal? <;> simp [r1] at h; cases r2 : vb.toReal? <;> simp [r2] at h)

private theorem eval_ne_real_lit {L : Launch 𝕜} {M₀ : Mem 𝕜} {z : ℤ} (r : ExtReal 𝕜) :
    eval binding params L M₀ (.lit z) ≠ some (.real r) := by
  simp [Spec.Lowering.eval]

private theorem eval_ne_real_ite {L : Launch 𝕜} {M₀ : Mem 𝕜} {c a b : Layout.Expr}
    (ha : ∀ r : ExtReal 𝕜, eval binding params L M₀ a ≠ some (.real r))
    (hb : ∀ r : ExtReal 𝕜, eval binding params L M₀ b ≠ some (.real r)) (r : ExtReal 𝕜) :
    eval binding params L M₀ (.ite c a b) ≠ some (.real r) := by
  intro h; unfold Spec.Lowering.eval at h
  cases hc : eval binding params L M₀ c with
  | none => rw [hc] at h; exact hb r h
  | some vc =>
    rw [hc] at h
    cases vc with
    | int z =>
      simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h; exact ha r h; exact hb r h
    | pointer z _ =>
      simp only [SrcValue.toInt, Option.bind_eq_bind, Option.bind_some] at h
      split_ifs at h; exact ha r h; exact hb r h
    | real _ => simp [SrcValue.toInt] at h
    | str _ =>
      simp only at h
      split_ifs at h; exact hb r h; exact ha r h

private theorem eval_add_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x)) (hb : eval binding params L M b = some (.int y)) :
    eval binding params L M (.add a b) = some (.int (x + y)) := by rw [Spec.Lowering.eval, ha, hb]; rfl

private theorem eval_sub_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x)) (hb : eval binding params L M b = some (.int y)) :
    eval binding params L M (.sub a b) = some (.int (x - y)) := by rw [Spec.Lowering.eval, ha, hb]; rfl

private theorem eval_mul_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x)) (hb : eval binding params L M b = some (.int y)) :
    eval binding params L M (.mul a b) = some (.int (x * y)) := by rw [Spec.Lowering.eval, ha, hb]; rfl

private theorem eval_div_ints {μ : Type} [MemRead μ 𝕜] {L : Launch 𝕜} {M : μ} {a b : Layout.Expr} {x y : ℤ}
    (ha : eval binding params L M a = some (.int x)) (hb : eval binding params L M b = some (.int y)) (hy : y ≠ 0) :
    eval binding params L M (.div a b) = some (.int (x.tdiv y)) := by
  rw [Spec.Lowering.eval, ha, hb]
  simp only [Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    SrcValue.toInt, Option.some.injEq, hy, ite_false]

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hgx_pos     : 0 < L.nctaid.x
  hgy         : L.nctaid.y = 1
  hgz         : L.nctaid.z = 1
  hB_eq       : (sz.B : ℤ) = paramInt L 20 .w32
  hH_eq       : ((sz.Hk * sz.G : Nat) : ℤ) = paramInt L 2292 .w32
  hseqq_eq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 1608 .w32
  hseqq_nn    : 0 ≤ paramInt L 1608 .w32
  hseqq_lt31  : paramInt L 1608 .w32 < 2 ^ 31
  hnsplits_1  : ∀ b : Fin sz.B, sz.numSplits b = 1
  hcuq_0      : MemRead.intAt? L.param 1536 .w64 = some 0
  hload_20    : MemRead.load L.param 20 .w32 = some (.int (paramInt L 20 .w32))
  hload_1608  : MemRead.load L.param 1608 .w32 = some (.int (paramInt L 1608 .w32))
  hload_1792  : MemRead.load L.param 1792 .w64 = some (.int (paramInt L 1792 .w64))
  hload_1840  : MemRead.load L.param 1840 .w64 = some (.int (paramInt L 1840 .w64))
  hload_1848  : MemRead.load L.param 1848 .w64 = some (.int (paramInt L 1848 .w64))
  hload_2276  : MemRead.load L.param 2276 .w32 = some (.int (paramInt L 2276 .w32))
  hload_2280  : MemRead.load L.param 2280 .w32 = some (.int (paramInt L 2280 .w32))
  hload_2284  : MemRead.load L.param 2284 .w32 = some (.int (paramInt L 2284 .w32))
  hload_2288  : MemRead.load L.param 2288 .w32 = some (.int (paramInt L 2288 .w32))
  hload_2292  : MemRead.load L.param 2292 .w32 = some (.int (paramInt L 2292 .w32))
  hload_2296  : MemRead.load L.param 2296 .w32 = some (.int (paramInt L 2296 .w32))
  hload_2300  : MemRead.load L.param 2300 .w32 = some (.int (paramInt L 2300 .w32))
  hp1792_rng  : 0 ≤ paramInt L 1792 .w64 ∧ paramInt L 1792 .w64 < 2 ^ 64
  hp1840_rng  : 0 ≤ paramInt L 1840 .w64 ∧ paramInt L 1840 .w64 < 2 ^ 64
  hp1848_rng  : 0 ≤ paramInt L 1848 .w64 ∧ paramInt L 1848 .w64 < 2 ^ 64
  hint_1792   : MemRead.intAt? L.param 1792 .w64 = some (paramInt L 1792 .w64)
  hint_1800   : ∃ r, MemRead.intAt? L.param 1800 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1840 .w64)
  hint_1808   : ∃ r, MemRead.intAt? L.param 1808 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1848 .w64)
  hm_block    : paramInt L 2280 .w32 = (paramInt L 1608 .w32 + 127) / 128
  hm_block_r  : 0 ≤ paramInt L 2280 .w32 ∧ paramInt L 2280 .w32 < 2 ^ 31
  hhead_r     : 0 ≤ paramInt L 2292 .w32 ∧ paramInt L 2292 .w32 < 2 ^ 31
  hB_r        : 0 ≤ paramInt L 20 .w32 ∧ paramInt L 20 .w32 < 2 ^ 31
  htotal_eq   : paramInt L 2276 .w32 = paramInt L 2280 .w32 * paramInt L 2292 .w32 * paramInt L 20 .w32
  htotal_r    : 0 ≤ paramInt L 2276 .w32 ∧ paramInt L 2276 .w32 < 2 ^ 31
  htotal_sm   : paramInt L 2276 .w32 + (L.nctaid.x : ℤ) ≤ 2147483648
  hp2284_r    : 0 ≤ paramInt L 2284 .w32 ∧ paramInt L 2284 .w32 < 2 ^ 32
  hp2288_r    : 0 ≤ paramInt L 2288 .w32 ∧ paramInt L 2288 .w32 < 2 ^ 32
  hp2296_r    : 0 ≤ paramInt L 2296 .w32 ∧ paramInt L 2296 .w32 < 2 ^ 32
  hp2300_r    : 0 ≤ paramInt L 2300 .w32 ∧ paramInt L 2300 .w32 < 2 ^ 32
  hfd_mblock  : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 2280 .w32 →
      (if paramInt L 2280 .w32 = 1 then n else (n * paramInt L 2284 .w32 / 2 ^ 32) / 2 ^ (paramInt L 2288 .w32).toNat) =
        n / paramInt L 2280 .w32
  hfd_head    : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 2292 .w32 →
      (if paramInt L 2292 .w32 = 1 then n else (n * paramInt L 2296 .w32 / 2 ^ 32) / 2 ^ (paramInt L 2300 .w32).toNat) =
        n / paramInt L 2292 .w32
  htmaO       : ∃ m s0 s1 s2 s3 pO st0 st2 st3,
      TMap5FactsW L .w16 1984 sz.Dv (paramInt L 1608 .w32).toNat (sz.Hk * sz.G) sz.B 1 m s0 s1 s2 s3 ∧
      m.box = [64, 128, 1, 1, 1] ∧
      MemRead.intAt? L.param 1600 .w64 = some pO ∧
      MemRead.intAt? L.param 1632 .w64 = some st0 ∧
      MemRead.intAt? L.param 1640 .w64 = some st2 ∧
      MemRead.intAt? L.param 1648 .w64 = some st3 ∧
      (m.base : ℤ) = pO ∧
      (s0 : ℤ) / 2 = signedBits .w64 st0 ∧
      (s1 : ℤ) / 2 = signedBits .w64 st2 ∧
      (s2 : ℤ) / 2 = signedBits .w64 st3

set_option maxHeartbeats 8000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀) :
    ConcretePreFacts L sz := by
  have p20   := cuda_param_facts hC "mainloop.shape_Q[3]" 20 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p1608 := cuda_param_facts hC "epilogue.shape_O[0]" 1608 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p1792 := cuda_param_facts hC "epilogue.ptr_LSE" 1792 (.pointer (.float .fp32)) .w64 rfl rfl (fun _ h => nomatch h)
  have p1840 := cuda_param_facts hC "epilogue.stride_LSE_packed[1]" 1840 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p1848 := cuda_param_facts hC "epilogue.stride_LSE_packed[2]" 1848 (.int .w64 true) .w64 rfl rfl (fun _ h => nomatch h)
  have p2276 := cuda_param_facts hC "scheduler.total_blocks" 2276 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p2280 := cuda_param_facts hC "scheduler.m_block_divmod.divisor" 2280 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p2284 := cuda_param_facts hC "scheduler.m_block_divmod.multiplier" 2284 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
  have p2288 := cuda_param_facts hC "scheduler.m_block_divmod.shift_right" 2288 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
  have p2292 := cuda_param_facts hC "scheduler.head_divmod.divisor" 2292 (.int .w32 true) .w32 rfl rfl (fun _ h => nomatch h)
  have p2296 := cuda_param_facts hC "scheduler.head_divmod.multiplier" 2296 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
  have p2300 := cuda_param_facts hC "scheduler.head_divmod.shift_right" 2300 (.int .w32 false) .w32 rfl rfl (fun _ h => nomatch h)
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnFwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_h0, _h1, hv_seqq, _h3, _h4, hv_nsplits, _h6, _h7, _h8, _h9,
    _h10, _h11, _h12, _h13, _h14, _h15, _h16, _h17, _h18, _h19,
    _h20, _h21, _h22, _h23, hv_B, hv_H, _h26, _h27, _h28, hv_Dv,
    _h30, _h31, _h32, _h33, _h34, _h35, _h36, _h37, _h38, _h39,
    _h40, _h41, _h42, _h43, hv_shO, _h45, _h46, _h47, _h48, hv_tmaO,
    _h50, hv_packed, _h52, _h53, _h54, _h55, _h56, _h57, _h58, hv_varlen,
    _h60, _h61, hv_split1, _h63, _h64, hv_hw, hv_sched, _h67, _h68, _h69,
    hv_fd_sched, hv_sched_ovf, _h72, hv_grid, _h74⟩
  clear _h0 _h1 _h3 _h4 _h6 _h7 _h8 _h9 _h10 _h11 _h12 _h13 _h14 _h15 _h16 _h17 _h18 _h19
    _h20 _h21 _h22 _h23 _h26 _h27 _h28 _h30 _h31 _h32 _h33 _h34 _h35 _h36 _h37 _h38 _h39
    _h40 _h41 _h42 _h43 _h45 _h46 _h47 _h48 _h50 _h52 _h53 _h54 _h55 _h56 _h57 _h58 _h60
    _h61 _h63 _h64 _h67 _h68 _h69 _h72 _h74
  dsimp only [Spec.TensorLayout.of, Spec.HasShape.shape] at hv_seqq hv_nsplits
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false, ite_true,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_seqq hv_nsplits hv_B hv_H hv_Dv hv_shO hv_tmaO hv_packed hv_varlen hv_split1 hv_hw hv_sched
       hv_fd_sched hv_sched_ovf hv_grid
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_seqq hv_nsplits hv_B hv_H hv_Dv hv_shO hv_tmaO hv_packed hv_varlen hv_split1 hv_hw hv_sched
       hv_fd_sched hv_sched_ovf hv_grid
  have hVarlen0 : (eval binding params L M₀ (.var "Varlen")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hSplit0  : (eval binding params L M₀ (.var "Split")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hPack0   : (eval binding params L M₀ (.var "PackGQA")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hCaus0   : (eval binding params L M₀ (.var "Is_causal")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have hLoc0    : (eval binding params L M₀ (.var "Is_local")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have ev_Cs0   : eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.ClusterShape").get (.lit 0)) = some (.int 1) :=
    eval_get_compile (arr := "CollectiveMainloop.ClusterShape") (full := "CollectiveMainloop.ClusterShape[0]") (k := 0) rfl rfl
  have hNsd0 : (eval binding params L M₀ (.var "scheduler.num_splits_dynamic_ptr")).bind SrcValue.toInt = some 0 := eval_compile_int rfl
  have eval_ite_false : ∀ {c e1 e2 : Layout.Expr},
      (eval binding params L M₀ c).bind SrcValue.toInt = some 0 →
      eval binding params L M₀ (.ite c e1 e2) = eval binding params L M₀ e2 := by
    intro c e1 e2 hc
    dsimp only [Spec.Lowering.eval]
    cases h1 : eval binding params L M₀ c with
    | none => simp [h1] at hc
    | some vc =>
      rw [h1] at hc; cases vc <;> simp [SrcValue.toInt] at hc
      · subst hc; simp [SrcValue.toInt]
      · subst hc; simp [SrcValue.toInt]
  have ev_Q3 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 3)) =
      some (.int (signedBits .w32 (paramInt L 20 .w32))) :=
    eval_get_param_s32 (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[3]") (k := 3) (off := 20) rfl rfl p20.2.1
  have ev_O0 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 1608 .w32))) :=
    eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[0]") (k := 0) (off := 1608) rfl rfl p1608.2.1
  have ev_p2276 : eval binding params L M₀ (.var "scheduler.total_blocks") = some (.int (signedBits .w32 (paramInt L 2276 .w32))) :=
    eval_param_s32 (name := "scheduler.total_blocks") (off := 2276) rfl p2276.2.1
  have ev_p2280 : eval binding params L M₀ (.var "scheduler.m_block_divmod.divisor") = some (.int (signedBits .w32 (paramInt L 2280 .w32))) :=
    eval_param_s32 (name := "scheduler.m_block_divmod.divisor") (off := 2280) rfl p2280.2.1
  have ev_p2284 : eval binding params L M₀ (.var "scheduler.m_block_divmod.multiplier") = some (.int (paramInt L 2284 .w32)) :=
    eval_param_u32 (name := "scheduler.m_block_divmod.multiplier") (off := 2284) rfl p2284.2.1
  have ev_p2288 : eval binding params L M₀ (.var "scheduler.m_block_divmod.shift_right") = some (.int (paramInt L 2288 .w32)) :=
    eval_param_u32 (name := "scheduler.m_block_divmod.shift_right") (off := 2288) rfl p2288.2.1
  have ev_p2292 : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = some (.int (signedBits .w32 (paramInt L 2292 .w32))) :=
    eval_param_s32 (name := "scheduler.head_divmod.divisor") (off := 2292) rfl p2292.2.1
  have ev_p2296 : eval binding params L M₀ (.var "scheduler.head_divmod.multiplier") = some (.int (paramInt L 2296 .w32)) :=
    eval_param_u32 (name := "scheduler.head_divmod.multiplier") (off := 2296) rfl p2296.2.1
  have ev_p2300 : eval binding params L M₀ (.var "scheduler.head_divmod.shift_right") = some (.int (paramInt L 2300 .w32)) :=
    eval_param_u32 (name := "scheduler.head_divmod.shift_right") (off := 2300) rfl p2300.2.1
  have hB_s : signedBits .w32 (paramInt L 20 .w32) = (sz.B : ℤ) := by
    rw [eval_ite_false hVarlen0] at hv_B
    have h := eval_int_of_or_real hv_B (eval_ne_real_get_s32 (M₀ := M₀) (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[3]") (k := 3) (off := 20) rfl rfl)
    rw [ev_Q3] at h; simpa using h
  have hB_r_sb := signedBits_w32_nonneg_lt p20.2.2.1 p20.2.2.2 (by rw [hB_s]; exact Nat.cast_nonneg sz.B)
  have hB_r : 0 ≤ paramInt L 20 .w32 ∧ paramInt L 20 .w32 < 2 ^ 31 := ⟨p20.2.2.1, hB_r_sb.1⟩
  have hB_eq : (sz.B : ℤ) = paramInt L 20 .w32 := by omega
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 2)) = some (.int ((sz.Hk * sz.G : Nat) : ℤ)) := by
    have h := eval_int_of_or_real hv_H (eval_ne_real_get_s32 (M₀ := M₀) (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[2]") (k := 2) (off := 16) rfl rfl)
    simpa only [Nat.cast_mul] using h
  have ev_Dv : eval binding params L M₀ (.var "mainloop.headdim_v") = some (.int (sz.Dv : ℤ)) :=
    eval_int_of_or_real hv_Dv (eval_ne_real_param_s32 (M₀ := M₀) (name := "mainloop.headdim_v") (off := 144) rfl)
  have hvarlen_et := evalTrue_ite_false hVarlen0 (holds_et hv_varlen (eval_ne_real_ite eval_ne_real_lit eval_ne_real_and))
  obtain ⟨hcuq_et, hrest1⟩ := evalTrue_and hvarlen_et
  obtain ⟨_, hrest2⟩ := evalTrue_and hrest1
  obtain ⟨hseqused_et, _⟩ := evalTrue_and hrest2
  have hcuq_0 : MemRead.intAt? L.param 1536 .w64 = some 0 :=
    eval_var_eq_zero_ptr (name := "mainloop.cu_seqlens_q") (off := 1536) rfl hcuq_et
  have hseqused_0 : MemRead.intAt? L.param 1560 .w64 = some 0 :=
    eval_var_eq_zero_ptr (name := "mainloop.seqused_q") (off := 1560) rfl hseqused_et
  have hcuq_ev0 : (eval binding params L M₀ (.var "mainloop.cu_seqlens_q")).bind SrcValue.toInt = some 0 := by
    rw [eval_param_ptr (name := "mainloop.cu_seqlens_q") (off := 1536) rfl hcuq_0]; rfl
  have hseqused_ev0 : (eval binding params L M₀ (.var "mainloop.seqused_q")).bind SrcValue.toInt = some 0 := by
    rw [eval_param_ptr (name := "mainloop.seqused_q") (off := 1560) rfl hseqused_0]; rfl
  have hnsplits_p1 : ∃ r, MemRead.intAt? L.param 1520 .w32 = some r ∧ signedBits .w32 r = 1 := by
    have hsp := evalTrue_ite_false hSplit0 (holds_et hv_split1 (eval_ne_real_ite eval_ne_real_lt eval_ne_real_eq))
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hsp
    simp only [Spec.Lowering.eval, Spec.Layout.Expr.ofNat_eq, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    subst ha2; exact eval_param_s32_some (name := "mainloop.num_splits") (off := 1520) rfl ha1
  have ev_nsplits : eval binding params L M₀ (.var "mainloop.num_splits") = some (.int 1) := by
    obtain ⟨r, hr, hs⟩ := hnsplits_p1
    rw [eval_param_s32 (name := "mainloop.num_splits") (off := 1520) rfl hr, hs]
  have hnsplits_1 : ∀ b : Fin sz.B, sz.numSplits b = 1 := by
    intro b
    have hb := hv_nsplits ⟨b, ()⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil, Nat.cast_zero] at hb
    rw [eval_ite_false hNsd0, ev_nsplits] at hb
    simp only [Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at hb
    omega
  obtain ⟨hshO0, hshO_r1⟩ := evalTrue_and (holds_et hv_shO eval_ne_real_and)
  obtain ⟨hshO1, hshO_r2⟩ := evalTrue_and hshO_r1
  obtain ⟨hshO2, hshO_r3⟩ := evalTrue_and hshO_r2
  obtain ⟨hshO3, hshO4⟩ := evalTrue_and hshO_r3
  have ev_Q0_eq_O0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 1608 .w32))) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO0
    rw [ev_O0] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[0]") (k := 0) (off := 8) rfl rfl ha2
    rw [eval_get_param_s32 (arr := "mainloop.shape_Q") (full := "mainloop.shape_Q[0]") (k := 0) (off := 8) rfl rfl hr, hs]
  have ev_O1 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 1)) = some (.int (sz.Dv : ℤ)) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO1
    rw [ev_Dv] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[1]") (k := 1) (off := 1612) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[1]") (k := 1) (off := 1612) rfl rfl hr, hs]
  have ev_O2 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 2)) = some (.int ((sz.Hk * sz.G : Nat) : ℤ)) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO2
    rw [ev_Q2] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[2]") (k := 2) (off := 1616) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[2]") (k := 2) (off := 1616) rfl rfl hr, hs]
  have ev_O3 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 3)) = some (.int (sz.B : ℤ)) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO3
    rw [ev_Q3, hB_s] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[3]") (k := 3) (off := 1620) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[3]") (k := 3) (off := 1620) rfl rfl hr, hs]
  have ev_O4 : eval binding params L M₀ ((Layout.Expr.var "epilogue.shape_O").get (.lit 4)) = some (.int 1) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hshO4
    rw [ev_nsplits] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; subst ha2
    obtain ⟨r, hr, hs⟩ := eval_get_s32_some (arr := "epilogue.shape_O") (full := "epilogue.shape_O[4]") (k := 4) (off := 1624) rfl rfl ha1
    rw [eval_get_param_s32 (arr := "epilogue.shape_O") (full := "epilogue.shape_O[4]") (k := 4) (off := 1624) rfl rfl hr, hs]
  -- TMA store O descriptor
  have htmaO_et := evalTrue_ite_false hPack0 (evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
    (holds_et hv_tmaO (eval_ne_real_ite eval_ne_real_lit
      (eval_ne_real_ite eval_ne_real_lit
        (eval_ne_real_ite eval_ne_real_lit eval_ne_real_and))))))
  obtain ⟨htO_base, htO_r1⟩ := evalTrue_and htmaO_et
  obtain ⟨htO_s1, htO_r2⟩ := evalTrue_and htO_r1
  obtain ⟨htO_s2, htO_r3⟩ := evalTrue_and htO_r2
  obtain ⟨htO_s3, htO_r4⟩ := evalTrue_and htO_r3
  obtain ⟨_htO_s4, htO_r5⟩ := evalTrue_and htO_r4
  obtain ⟨htO_d0, htO_r6⟩ := evalTrue_and htO_r5
  obtain ⟨htO_d1, htO_r7⟩ := evalTrue_and htO_r6
  obtain ⟨htO_d2, htO_r8⟩ := evalTrue_and htO_r7
  obtain ⟨htO_d3, htO_d4⟩ := evalTrue_and htO_r8
  have ⟨mO, hmO, hmO_elem, hmO_box⟩ : ∃ m, L.tmaps 1984 = some m ∧ m.elem = .w16 ∧ m.box = [64, 128, 1, 1, 1] := by
    have hmem : ∃ td, ("epilogue.tma_store_O", td) ∈ tensorDescs ∧ td.box = [64, 128, 1, 1, 1] := by simp [tensorDescs]
    obtain ⟨td, htd_mem, htd_box⟩ := hmem
    have hb : binding "epilogue.tma_store_O" = some (.tensorMap ptxParam0.name 1984 .base (.pointer (.float .bf16))) := rfl
    obtain ⟨m, hm, helem, hbox, _⟩ := hdescs ("epilogue.tma_store_O", td) htd_mem ptxParam0.name 1984 (.float .bf16) hb ptxParam0 hp0_mem rfl
    rw [hp0_off, Nat.zero_add] at hm
    simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16, Option.some.injEq] at helem
    exact ⟨m, hm, helem.symm, hbox.trans htd_box⟩
  have hseqq_nn_lt : 0 ≤ paramInt L 1608 .w32 ∧ paramInt L 1608 .w32 < 2 ^ 31 ∧
      signedBits .w32 (paramInt L 1608 .w32) = paramInt L 1608 .w32 ∧
      mO.dims[1]? = some (paramInt L 1608 .w32).toNat := by
    have ⟨hp0, hplt⟩ : 0 ≤ paramInt L 1608 .w32 ∧ paramInt L 1608 .w32 < 2 ^ 32 := p1608.2.2
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d1
    rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[1]") (idx := 1) (k := 1) rfl rfl] at ha1
    rw [ev_O0] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
    cases hd1 : mO.dims[1]? with
    | none => simp [hd1] at ha1
    | some d1 =>
      simp only [hd1, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
      have hnn : 0 ≤ signedBits .w32 (paramInt L 1608 .w32) := by omega
      have ⟨hlt, hsb⟩ := signedBits_w32_nonneg_lt hp0 hplt hnn
      exact ⟨hp0, hlt, hsb, by congr 1; omega⟩
  have hseqq_nn := hseqq_nn_lt.1
  have hseqq_lt31 := hseqq_nn_lt.2.1
  have hseqq_sb := hseqq_nn_lt.2.2.1
  have hmO_d1 := hseqq_nn_lt.2.2.2
  have hseqq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 1608 .w32 := by
    intro b
    have hb := hv_seqq ⟨b, ()⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil, Nat.cast_zero] at hb
    rw [eval_ite_false hseqused_ev0, eval_ite_false hcuq_ev0, ev_Q0_eq_O0, hseqq_sb] at hb
    simp only [Option.some.injEq, SrcValue.int.injEq, reduceCtorEq, false_and, exists_false, or_false] at hb
    exact hb.symm
  have htmaO : ∃ m s0 s1 s2 s3 pO st0 st2 st3,
      TMap5FactsW L .w16 1984 sz.Dv (paramInt L 1608 .w32).toNat (sz.Hk * sz.G) sz.B 1 m s0 s1 s2 s3 ∧
      m.box = [64, 128, 1, 1, 1] ∧
      MemRead.intAt? L.param 1600 .w64 = some pO ∧
      MemRead.intAt? L.param 1632 .w64 = some st0 ∧
      MemRead.intAt? L.param 1640 .w64 = some st2 ∧
      MemRead.intAt? L.param 1648 .w64 = some st3 ∧
      (m.base : ℤ) = pO ∧ (s0 : ℤ) / 2 = signedBits .w64 st0 ∧
      (s1 : ℤ) / 2 = signedBits .w64 st2 ∧ (s2 : ℤ) / 2 = signedBits .w64 st3 := by
    have hmO_d0 : mO.dims[0]? = some sz.Dv := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d0
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[0]") (idx := 0) (k := 0) rfl rfl] at ha1
      rw [ev_O1] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[0]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    have hmO_d2 : mO.dims[2]? = some (sz.Hk * sz.G) := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d2
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[2]") (idx := 2) (k := 2) rfl rfl] at ha1
      rw [ev_O2] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[2]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    have hmO_d3 : mO.dims[3]? = some sz.B := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d3
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[3]") (idx := 3) (k := 3) rfl rfl] at ha1
      rw [ev_O3] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[3]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    have hmO_d4 : mO.dims[4]? = some 1 := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_d4
      rw [eval_tmap_dim hmO (full := "epilogue.tma_store_O.dim[4]") (idx := 4) (k := 4) rfl rfl] at ha1
      rw [ev_O4] at ha2; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2
      cases hd : mO.dims[4]? with
      | none => simp [hd] at ha1
      | some d => simp only [hd, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; congr 1; omega
    obtain ⟨s0, s1, s2, s3, htf⟩ := extract_tmap5W_of_box5 hT hmO hmO_elem (by rw [hmO_box]; rfl) hmO_d0 hmO_d1 hmO_d2 hmO_d3 hmO_d4
    obtain ⟨pO, hpO, hbase_eq⟩ : ∃ pO, MemRead.intAt? L.param 1600 .w64 = some pO ∧ (mO.base : ℤ) = pO := by
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htO_base
      have htb : binding "epilogue.tma_store_O" = some (.tensorMap ptxParam0.name 1984 .base (.pointer (.float .bf16))) := rfl
      simp only [Spec.Lowering.eval, srcVar, htb, hp0_find, hp0_off, Nat.zero_add, hmO,
        Option.bind_eq_bind, Option.bind_some, Option.map_some, SrcValue.toInt, Option.some.injEq] at ha1
      exact ⟨a, eval_param_ptr_some (name := "epilogue.ptr_O") (off := 1600) rfl ha2, ha1⟩
    have extract_str : ∀ (idx : Nat) (k : ℤ) (full : String) (sk : Nat) (ek : ℤ) (efull : String) (eoff : Nat),
        mO.strides[idx]? = some sk →
        ((Layout.Expr.var "epilogue.tma_store_O.stride").get (.lit k)).toString = full →
        binding full = some (.tensorMap ptxParam0.name 1984 (.stride idx 2) (.int .w64 true)) →
        ((Layout.Expr.var "epilogue.stride_O").get (.lit ek)).toString = efull →
        binding efull = some (.param ptxParam0.name eoff (.int .w64 true)) →
        EvalTrue binding params L M₀ (.eq ((Layout.Expr.var "epilogue.tma_store_O.stride").get (.lit k)) ((Layout.Expr.var "epilogue.stride_O").get (.lit ek))) →
        ∃ st, MemRead.intAt? L.param eoff .w64 = some st ∧ (sk : ℤ) / 2 = signedBits .w64 st := by
      intro idx k full sk ek efull eoff hsk hf1 hb1 hf2 hb2 heq
      obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int heq
      rw [eval_tmap_stride hmO hf1 hb1, hsk] at ha1
      simp only [Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1
      obtain ⟨st, hst, hss⟩ := eval_get_s64_some hf2 hb2 ha2
      have hdiv : ((sk / 2 : ℕ) : ℤ) = (sk : ℤ) / 2 := by omega
      exact ⟨st, hst, hdiv ▸ ha1.trans hss.symm⟩
    have hms := htf.hstr
    obtain ⟨st0, hst0, hs0_eq⟩ := extract_str 0 1 "epilogue.tma_store_O.stride[1]" s0 0 "epilogue.stride_O[0]" 1632 (by simp [hms]) rfl rfl rfl rfl htO_s1
    obtain ⟨st2, hst2, hs1_eq⟩ := extract_str 1 2 "epilogue.tma_store_O.stride[2]" s1 2 "epilogue.stride_O[2]" 1640 (by simp [hms]) rfl rfl rfl rfl htO_s2
    obtain ⟨st3, hst3, hs2_eq⟩ := extract_str 2 3 "epilogue.tma_store_O.stride[3]" s2 3 "epilogue.stride_O[3]" 1648 (by simp [hms]) rfl rfl rfl rfl htO_s3
    exact ⟨mO, s0, s1, s2, s3, pO, st0, st2, st3, htf, hmO_box, hpO, hst0, hst2, hst3, hbase_eq, hs0_eq, hs1_eq, hs2_eq⟩
  -- LSE packed strides
  have hpacked_et := evalTrue_ite_false hPack0 (holds_et hv_packed (eval_ne_real_ite eval_ne_real_lit eval_ne_real_and))
  have hpacked_lse :
      EvalTrue binding params L M₀ (.eq ((Layout.Expr.var "epilogue.stride_LSE_packed").get (.lit 1)) ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 1))) ∧
      EvalTrue binding params L M₀ (.eq ((Layout.Expr.var "epilogue.stride_LSE_packed").get (.lit 2)) ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 2))) := by
    have h := hpacked_et
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩; rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨_, h⟩
    rcases evalTrue_and h with ⟨h1, h⟩
    rcases evalTrue_and h with ⟨h2, _⟩
    exact ⟨h1, h2⟩
  have hint_1800 : ∃ r, MemRead.intAt? L.param 1800 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1840 .w64) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hpacked_lse.1
    rw [eval_get_param_s64 (arr := "epilogue.stride_LSE_packed") (full := "epilogue.stride_LSE_packed[1]") (k := 1) (off := 1840) rfl rfl p1840.2.1] at ha1
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    exact eval_get_s64_some (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[1]") (k := 1) (off := 1800) rfl rfl ha2
  have hint_1808 : ∃ r, MemRead.intAt? L.param 1808 .w64 = some r ∧ signedBits .w64 r = signedBits .w64 (paramInt L 1848 .w64) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hpacked_lse.2
    rw [eval_get_param_s64 (arr := "epilogue.stride_LSE_packed") (full := "epilogue.stride_LSE_packed[2]") (k := 2) (off := 1848) rfl rfl p1848.2.1] at ha1
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    exact eval_get_s64_some (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[2]") (k := 2) (off := 1808) rfl rfl ha2
  -- Grid & hw_info.sm_count
  have ev_gx : eval binding params L M₀ (.var "gridDim.x") = some (.int (L.nctaid.x : ℤ)) := by
    have hb : binding "gridDim.x" = some (.sreg .nctaidX) := rfl; simp only [Spec.Lowering.eval, srcVar, hb]; rfl
  have ev_gy : eval binding params L M₀ (.var "gridDim.y") = some (.int (L.nctaid.y : ℤ)) := by
    have hb : binding "gridDim.y" = some (.sreg .nctaidY) := rfl; simp only [Spec.Lowering.eval, srcVar, hb]; rfl
  have ev_gz : eval binding params L M₀ (.var "gridDim.z") = some (.int (L.nctaid.z : ℤ)) := by
    have hb : binding "gridDim.z" = some (.sreg .nctaidZ) := rfl; simp only [Spec.Lowering.eval, srcVar, hb]; rfl
  have ev_sm : eval binding params L M₀ (.var "hw_info.sm_count") = some (.int (L.nctaid.x : ℤ)) := by
    have hgx_et := holds_et hv_grid.1 eval_ne_real_eq
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hgx_et
    rw [ev_gx] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    rw [eval_ite_false hVarlen0, eval_ite_false hSplit0] at ha2
    obtain ⟨r, hr, hs⟩ := eval_param_s32_some (name := "hw_info.sm_count") (off := 2244) rfl ha2
    rw [eval_param_s32 (name := "hw_info.sm_count") (off := 2244) rfl hr, hs]
  have hgx_pos : 0 < L.nctaid.x := by
    have hhw := holds_et hv_hw eval_ne_real_and
    rcases evalTrue_and hhw with ⟨_, hhw⟩; rcases evalTrue_and hhw with ⟨hsm_pos, _⟩
    have hlt := evalTrue_lt_of_ints (e1 := .lit 0) (by rfl) (by rw [ev_sm]; rfl) hsm_pos; omega
  have hgy : L.nctaid.y = 1 := by
    have hgy_et := holds_et hv_grid.2.1 eval_ne_real_eq
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hgy_et
    rw [ev_gy] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    rw [eval_ite_false hVarlen0, eval_ite_false hSplit0] at ha2
    simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; omega
  have hgz : L.nctaid.z = 1 := by
    have hgz_et := holds_et hv_grid.2.2 eval_ne_real_eq
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hgz_et
    rw [ev_gz] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    rw [eval_ite_false hVarlen0, eval_ite_false hSplit0] at ha2
    simp only [Spec.Lowering.eval, Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; omega
  -- Scheduler facts & FastDivmods
  have hsched_et := evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
    (holds_et hv_sched (eval_ne_real_ite eval_ne_real_and
      (eval_ne_real_ite eval_ne_real_and eval_ne_real_and))))
  obtain ⟨hmb_eq_et, hsched_r⟩ := evalTrue_and hsched_et
  have hsched_r2 := evalTrue_ite_false hLoc0 (evalTrue_ite_false hCaus0 hsched_r)
  obtain ⟨hhead_eq_et, hsched_r3⟩ := evalTrue_and hsched_r2
  obtain ⟨_, htot_eq_et⟩ := evalTrue_and hsched_r3
  have hm_block_s : signedBits .w32 (paramInt L 2280 .w32) = (paramInt L 1608 .w32 + 127) / 128 := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hmb_eq_et
    rw [ev_p2280] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    have hpack_rhs : (eval binding params L M₀ (.ite (.var "PackGQA")
        (.div (.sub (.add ((Layout.Expr.var "mainloop.shape_Q").get (.lit 2)) ((Layout.Expr.var "mainloop.shape_K").get (.lit 2))) (.lit 1))
          ((Layout.Expr.var "mainloop.shape_K").get (.lit 2))) (.lit 1))) = some (.int 1) := by
      rw [eval_ite_false hPack0]; rfl
    have hkbm : eval binding params L M₀ (.var "kBlockM") = some (.int 128) := by
      have hb : binding "kBlockM" = some (.compileTime 128) := rfl; simp only [Spec.Lowering.eval, srcVar, hb]
    have htd1 : (paramInt L 1608 .w32 * 1 + 128 - 1).tdiv 128 = (paramInt L 1608 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have htd2 : ((paramInt L 1608 .w32 + 127) / 128 + 1 - 1).tdiv 1 = (paramInt L 1608 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    have hq0_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 0)) = some (.int (paramInt L 1608 .w32)) := by
      rw [ev_Q0_eq_O0, hseqq_sb]
    have hrhs_ev := eval_mul_ints (eval_div_ints (eval_sub_ints (eval_add_ints
      (eval_div_ints (eval_sub_ints (eval_add_ints (eval_mul_ints hq0_ev hpack_rhs) hkbm) (show eval binding params L M₀ (.lit 1) = some (.int 1) from rfl))
        hkbm (by decide)) ev_Cs0) (show eval binding params L M₀ (.lit 1) = some (.int 1) from rfl)) ev_Cs0 (by decide)) ev_Cs0
    rw [hrhs_ev, htd1, htd2, mul_one] at ha2
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; exact ha2.symm
  have hm_block_r_sb := signedBits_w32_nonneg_lt p2280.2.2.1 p2280.2.2.2 (by omega)
  have hm_block_r : 0 ≤ paramInt L 2280 .w32 ∧ paramInt L 2280 .w32 < 2 ^ 31 := ⟨p2280.2.2.1, hm_block_r_sb.1⟩
  have hm_block_sb : signedBits .w32 (paramInt L 2280 .w32) = paramInt L 2280 .w32 := hm_block_r_sb.2
  have hm_block : paramInt L 2280 .w32 = (paramInt L 1608 .w32 + 127) / 128 := by omega
  have hhead_s : signedBits .w32 (paramInt L 2292 .w32) = ((sz.Hk * sz.G : Nat) : ℤ) := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int hhead_eq_et
    rw [ev_p2292] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    have hite : eval binding params L M₀ (.ite (.var "PackGQA")
        ((Layout.Expr.var "mainloop.shape_K").get (.lit 2)) ((Layout.Expr.var "mainloop.shape_Q").get (.lit 2))) =
        some (.int ((sz.Hk * sz.G : Nat) : ℤ)) := by rw [eval_ite_false hPack0, ev_Q2]
    rw [eval_mul_ints hite ev_nsplits] at ha2
    simp only [Option.bind_some, SrcValue.toInt, mul_one, Option.some.injEq] at ha2; exact ha2.symm
  have hhead_r_sb := signedBits_w32_nonneg_lt p2292.2.2.1 p2292.2.2.2 (by rw [hhead_s]; exact Nat.cast_nonneg _)
  have hhead_r : 0 ≤ paramInt L 2292 .w32 ∧ paramInt L 2292 .w32 < 2 ^ 31 := ⟨p2292.2.2.1, hhead_r_sb.1⟩
  have hhead_sb : signedBits .w32 (paramInt L 2292 .w32) = paramInt L 2292 .w32 := hhead_r_sb.2
  have hH_eq : ((sz.Hk * sz.G : Nat) : ℤ) = paramInt L 2292 .w32 := by omega
  have htotal_s : signedBits .w32 (paramInt L 2276 .w32) =
      paramInt L 2280 .w32 * paramInt L 2292 .w32 * paramInt L 20 .w32 := by
    obtain ⟨a, ha1, ha2⟩ := evalTrue_eq_int htot_eq_et
    rw [ev_p2276] at ha1; simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha1; subst ha1
    have hq3_ev : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (.lit 3)) = some (.int (paramInt L 20 .w32)) := by
      rw [ev_Q3, hB_s, hB_eq]
    have h2280_ev : eval binding params L M₀ (.var "scheduler.m_block_divmod.divisor") = some (.int (paramInt L 2280 .w32)) := by
      rw [ev_p2280, hm_block_sb]
    have h2292_ev : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = some (.int (paramInt L 2292 .w32)) := by
      rw [ev_p2292, hhead_sb]
    rw [eval_mul_ints (eval_mul_ints h2280_ev h2292_ev) hq3_ev] at ha2
    simp only [Option.bind_some, SrcValue.toInt, Option.some.injEq] at ha2; exact ha2.symm
  have htotal_nn : 0 ≤ signedBits .w32 (paramInt L 2276 .w32) := by
    rw [htotal_s]; exact mul_nonneg (mul_nonneg hm_block_r.1 hhead_r.1) hB_r.1
  have htotal_r_sb := signedBits_w32_nonneg_lt p2276.2.2.1 p2276.2.2.2 htotal_nn
  have htotal_r : 0 ≤ paramInt L 2276 .w32 ∧ paramInt L 2276 .w32 < 2 ^ 31 := ⟨p2276.2.2.1, htotal_r_sb.1⟩
  have htotal_sb : signedBits .w32 (paramInt L 2276 .w32) = paramInt L 2276 .w32 := htotal_r_sb.2
  have htotal_eq : paramInt L 2276 .w32 = paramInt L 2280 .w32 * paramInt L 2292 .w32 * paramInt L 20 .w32 := by omega
  have htotal_sm : paramInt L 2276 .w32 + (L.nctaid.x : ℤ) ≤ 2147483648 := by
    have hovf := evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
      (holds_et hv_sched_ovf (eval_ne_real_ite eval_ne_real_lit
        (eval_ne_real_ite eval_ne_real_lit eval_ne_real_le))))
    have h2276_ev : eval binding params L M₀ (.var "scheduler.total_blocks") = some (.int (paramInt L 2276 .w32)) := by
      rw [ev_p2276, htotal_sb]
    have hsum : (eval binding params L M₀ (.add (.var "scheduler.total_blocks") (.var "hw_info.sm_count"))).bind
        SrcValue.toInt = some (paramInt L 2276 .w32 + (L.nctaid.x : ℤ)) := by rw [eval_add_ints h2276_ev ev_sm]; rfl
    exact evalTrue_le_of_ints hsum (e2 := .lit 2147483648) (by rfl) hovf
  have hfd_sched_et := evalTrue_ite_false hSplit0 (evalTrue_ite_false hVarlen0
    (holds_et hv_fd_sched (eval_ne_real_ite eval_ne_real_lit
      (eval_ne_real_ite (eval_ne_real_ite eval_ne_real_and eval_ne_real_and)
        eval_ne_real_and))))
  obtain ⟨hfd_mb_et, hfd_r⟩ := evalTrue_and hfd_sched_et
  obtain ⟨hfd_hd_et, _⟩ := evalTrue_and hfd_r
  have hfd_mblock := evalTrue_fastDivmod (x := "scheduler.m_block_divmod")
    (by change eval binding params L M₀ (.var "scheduler.m_block_divmod.divisor") = _; rw [ev_p2280, hm_block_sb])
    ev_p2284 ev_p2288 p2288.2.2.1 hfd_mb_et
  have hfd_head := evalTrue_fastDivmod (x := "scheduler.head_divmod")
    (by change eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = _; rw [ev_p2292, hhead_sb])
    ev_p2296 ev_p2300 p2300.2.2.1 hfd_hd_et
  exact {
    hgx_pos, hgy, hgz, hB_eq, hH_eq, hseqq_eq, hseqq_nn, hseqq_lt31, hnsplits_1, hcuq_0
    hload_20 := p20.1, hload_1608 := p1608.1, hload_1792 := p1792.1
    hload_1840 := p1840.1, hload_1848 := p1848.1
    hload_2276 := p2276.1, hload_2280 := p2280.1, hload_2284 := p2284.1, hload_2288 := p2288.1
    hload_2292 := p2292.1, hload_2296 := p2296.1, hload_2300 := p2300.1
    hp1792_rng := p1792.2.2, hp1840_rng := p1840.2.2, hp1848_rng := p1848.2.2
    hint_1792 := p1792.2.1, hint_1800, hint_1808
    hm_block, hm_block_r, hhead_r, hB_r, htotal_eq, htotal_r, htotal_sm
    hp2284_r := p2284.2.2, hp2288_r := p2288.2.2, hp2296_r := p2296.2.2, hp2300_r := p2300.2.2
    hfd_mblock, hfd_head, htmaO
  }

private theorem eval_ite_split_and {L : Launch 𝕜} {M : Mem 𝕜} {e_cond a b : Layout.Expr} :
    eval binding params L M (.ite (.and (.var "Split") e_cond) a b) = eval binding params L M b := by
  have hb : binding "Split" = some (.compileTime 0) := rfl
  have hcond : eval binding params L M (.and (.var "Split") e_cond) = some (.int 0) := by
    simp only [Spec.Lowering.eval, srcVar, hb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, SrcValue.toInt, ite_true]
  rw [Spec.Lowering.eval, hcond]
  simp only [Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ne_eq, not_true_eq_false, ite_false]

private theorem eval_ite_cuq_false {L : Launch 𝕜} {M : Mem 𝕜}
    (hcuq0 : MemRead.intAt? L.param 1536 .w64 = some 0) {a b : Layout.Expr} :
    eval binding params L M (.ite (.var "mainloop.cu_seqlens_q") a b) = eval binding params L M b := by
  have hcuq : eval binding params L M (.var "mainloop.cu_seqlens_q") = some (.pointer 0 (.int .w32 true)) :=
    eval_param_ptr (name := "mainloop.cu_seqlens_q") (off := 1536) rfl hcuq0
  rw [Spec.Lowering.eval, hcuq]
  simp only [Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, ne_eq, not_true_eq_false, ite_false]

private theorem outputCell_O {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {pO st0 st2 st3 : ℤ}
    (hpO : MemRead.intAt? L.param 1600 .w64 = some pO)
    (hst0 : MemRead.intAt? L.param 1632 .w64 = some st0)
    (hst2 : MemRead.intAt? L.param 1640 .w64 = some st2)
    (hst3 : MemRead.intAt? L.param 1648 .w64 = some st3)
    {b h q d : Nat} (hb : b < sz.B) (hh : h < sz.Hk * sz.G)
    (hq : q < sz.seqlen_q ⟨b, hb⟩) (hd : d < sz.Dv) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (pO + ((b : ℤ) * signedBits .w64 st3 + (q : ℤ) * signedBits .w64 st0 +
             (h : ℤ) * signedBits .w64 st2 + (d : ℤ)) * 2) .w16 := by
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, rfl,
    ⟨⟨b, hb⟩, ⟨0, by rw [F.hnsplits_1 ⟨b, hb⟩]; decide⟩, ⟨h, hh⟩, ⟨q, hq⟩, ⟨d, hd⟩, ⟨⟩⟩,
    .float .bf16, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec, Spec.Layout.outputs,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape, cast_eq, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hpO_ev : eval binding params L M₀ (.var "epilogue.ptr_O") = some (.pointer pO (.float .bf16)) :=
    eval_param_ptr (name := "epilogue.ptr_O") (off := 1600) rfl hpO
  have hst0_ev : eval binding params L M₀ ((Layout.Expr.var "epilogue.stride_O").get (.lit 0)) = some (.int (signedBits .w64 st0)) :=
    eval_get_param_s64 (arr := "epilogue.stride_O") (full := "epilogue.stride_O[0]") (k := 0) (off := 1632) rfl rfl hst0
  have hst2_ev : eval binding params L M₀ ((Layout.Expr.var "epilogue.stride_O").get (.lit 2)) = some (.int (signedBits .w64 st2)) :=
    eval_get_param_s64 (arr := "epilogue.stride_O") (full := "epilogue.stride_O[2]") (k := 2) (off := 1640) rfl rfl hst2
  have hst3_ev : eval binding params L M₀ ((Layout.Expr.var "epilogue.stride_O").get (.lit 3)) = some (.int (signedBits .w64 st3)) :=
    eval_get_param_s64 (arr := "epilogue.stride_O") (full := "epilogue.stride_O[3]") (k := 3) (off := 1648) rfl rfl hst3
  have hb_term : eval binding params L M₀ (.ite (.var "mainloop.cu_seqlens_q")
      (.mul ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit (b : ℤ))) ((Layout.Expr.var "epilogue.stride_O").get (.lit 0)))
      (.mul (.lit (b : ℤ)) ((Layout.Expr.var "epilogue.stride_O").get (.lit 3)))) =
      some (.int ((b : ℤ) * signedBits .w64 st3)) := by
    rw [eval_ite_cuq_false F.hcuq_0, eval_mul_ints (show eval binding params L M₀ (.lit (b : ℤ)) = some (.int (b : ℤ)) from rfl) hst3_ev]
  have hoff_ev := eval_add_ints
    (eval_add_ints
      (eval_add_ints hb_term (eval_mul_ints (show eval binding params L M₀ (.lit (q : ℤ)) = some (.int (q : ℤ)) from rfl) hst0_ev))
      (eval_mul_ints (show eval binding params L M₀ (.lit (h : ℤ)) = some (.int (h : ℤ)) from rfl) hst2_ev))
    (show eval binding params L M₀ (.lit (d : ℤ)) = some (.int (d : ℤ)) from rfl)
  rw [Spec.Lowering.eval, eval_ite_split_and, eval_ite_split_and, hpO_ev, hoff_ev]; rfl

private theorem outputCell_LSE {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz) {b h q : Nat}
    (hb : b < sz.B) (hh : h < sz.Hk * sz.G) (hq : q < sz.seqlen_q ⟨b, hb⟩) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      (paramInt L 1792 .w64 +
        ((q : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 1840 .w64) +
         (b : ℤ) * signedBits .w64 (paramInt L 1848 .w64)) * 4) .w32 := by
  obtain ⟨r1800, hr1800, hs1800⟩ := F.hint_1800
  obtain ⟨r1808, hr1808, hs1808⟩ := F.hint_1808
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), _, rfl,
    ⟨⟨b, hb⟩, ⟨0, by rw [F.hnsplits_1 ⟨b, hb⟩]; decide⟩, ⟨h, hh⟩, ⟨q, hq⟩, ⟨⟩⟩,
    .float .fp32, ?_, rfl⟩
  dsimp only [MemSpec.of, memSpec, FlashAttnFwdSm90_spec, Spec.Layout.outputs,
    Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    Spec.HasShape.shape, cast_eq, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at]
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have hpLSE_ev : eval binding params L M₀ (.var "epilogue.ptr_LSE") = some (.pointer (paramInt L 1792 .w64) (.float .fp32)) :=
    eval_param_ptr (name := "epilogue.ptr_LSE") (off := 1792) rfl F.hint_1792
  have hs1_ev : eval binding params L M₀ ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 1)) = some (.int (signedBits .w64 r1800)) :=
    eval_get_param_s64 (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[1]") (k := 1) (off := 1800) rfl rfl hr1800
  have hs2_ev : eval binding params L M₀ ((Layout.Expr.var "epilogue.stride_LSE").get (.lit 2)) = some (.int (signedBits .w64 r1808)) :=
    eval_get_param_s64 (arr := "epilogue.stride_LSE") (full := "epilogue.stride_LSE[2]") (k := 2) (off := 1808) rfl rfl hr1808
  have hi_term : eval binding params L M₀ (.ite (.var "mainloop.cu_seqlens_q")
      (.add ((Layout.Expr.var "mainloop.cu_seqlens_q").get (.lit (b : ℤ))) (.lit (q : ℤ))) (.lit (q : ℤ))) =
      some (.int (q : ℤ)) := by rw [eval_ite_cuq_false F.hcuq_0]; rfl
  have hoff_ev := eval_add_ints
    (eval_add_ints hi_term (eval_mul_ints (show eval binding params L M₀ (.lit (h : ℤ)) = some (.int (h : ℤ)) from rfl) hs1_ev))
    (eval_mul_ints (show eval binding params L M₀ (.lit (b : ℤ)) = some (.int (b : ℤ)) from rfl) hs2_ev)
  rw [Spec.Lowering.eval, eval_ite_split_and, eval_ite_split_and, hpLSE_ev, hoff_ev, hs1800, hs1808]; rfl

private theorem outputCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hvm : ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {p : ℤ} {w : Width}
    (hoc : OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w) :
    0 ≤ p ∧ p + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  obtain ⟨lay, hlay, view, hv, fl, hfl, e, tgt, hev, htw⟩ := hoc
  exact (hvm lay hlay).2 view hv fl hfl e p tgt w hev htw

private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  (w = .w16 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w16) ∨
  (w = .w32 ∧
    ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) .w32)

/-! ## 3. Symbolic Arithmetic Evaluation Lemmas -/

private theorem toSigned_w32_of_bounds {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 31) :
    toSigned .w32 z = z := by unfold toSigned; simp [Width.bits]; omega

private theorem toSigned_w64_of_bounds {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 63) :
    toSigned .w64 z = z := by unfold toSigned; simp [Width.bits]; omega

private theorem toSigned_w64_eq_signedBits {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ 64) :
    toSigned .w64 z = signedBits .w64 z := by unfold toSigned signedBits; split_ifs <;> omega

private theorem add_toSigned_w64_mod (a b : ℤ) (ha0 : 0 ≤ a) (ha1 : a < 2 ^ 64)
    (hb0 : 0 ≤ b) (hb1 : b < 2 ^ 64) :
    (toSigned .w64 a + toSigned .w64 b) % 2 ^ 64 = (a + b) % 2 ^ 64 := by
  unfold toSigned; simp [Width.bits]; split_ifs <;> omega

private theorem emod_lse_3 (b a1 a2 a3 m : ℤ) :
    (b + (((a1 % m + a2 % m) % m + a3) % m * 4) % m) % m =
    (b + (a1 + a2 + a3) * 4) % m := by
  have h1 : (a1 % m + a2 % m) % m = (a1 + a2) % m := by
    rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  have h2 : ((a1 + a2) % m + a3) % m = (a1 + a2 + a3) % m := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  have h3 : ((a1 + a2 + a3) % m * 4) % m = ((a1 + a2 + a3) * 4) % m := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [h1, h2, h3, Int.add_emod, Int.emod_emod, ← Int.add_emod]

private theorem emod_lse_add32 (b a1 a2 a3 m : ℤ) :
    ((b + (a1 + a2 + a3) * 4) % m + 32) % m =
    (b + (a1 + a2 + (a3 + 8)) * 4) % m := by
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]; congr 1; ring

private theorem tma5_addr_even (base c0 c1 c2 c3 c4 s0 s1 s2 s3 : Nat)
    (hb : base % 16 = 0) (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0)
    (hs2 : s2 % 16 = 0) (hs3 : s3 % 16 = 0) :
    (base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2 + c4 * s3)) % 2 = 0 := by
  have hb2 : base % 2 = 0 := by omega
  have h02 : s0 % 2 = 0 := by omega
  have h12 : s1 % 2 = 0 := by omega
  have h22 : s2 % 2 = 0 := by omega
  have h32 : s3 % 2 = 0 := by omega
  simp [Nat.add_mod, Nat.mul_mod, hb2, h02, h12, h22, h32]

private theorem u_bits_and_m128 (u : Nat) (hu : u < 256) :
    bitsOf .w32 (u : ℤ) &&& bitsOf .w32 4294967168 = u / 128 * 128 := by
  interval_cases u <;> decide

private theorem q_bits_and_m8 (q : Nat) (hq : q < 32) :
    bitsOf .w32 (q : ℤ) &&& bitsOf .w32 4294967288 = q / 8 * 8 := by
  interval_cases q <;> decide

private theorem w_bits_and_67108862 (w : Nat) (hw : w < 2) :
    bitsOf .w32 (w : ℤ) &&& bitsOf .w32 67108862 = 0 := by
  interval_cases w <;> decide

private def lseRowInTile (t : Nat) : Nat :=
  let m := (t - 128) % 128
  (m / 4) % 8 + (m / 32) * 16 + ((t - 128) / 128) * 64

private theorem lseRowInTile_le (t : Nat) (h1 : 128 ≤ t) (h2 : t < 384) :
    lseRowInTile t ≤ 119 := by
  unfold lseRowInTile; dsimp only; omega

private theorem eval_isTidSub128 {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (h1 : 128 ≤ t) (h2 : t < 384)
    {u : SymTerm} (hu : isTidSub128 u = true) :
    u.eval env = some ((t - 128 : Nat) : ℤ) := by
  unfold isTidSub128 at hu; split at hu
  · simp [SymTerm.eval, htx, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hu

private theorem eval_isTidDiv128Bias {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (h1 : 128 ≤ t) (h2 : t < 384)
    {b : SymTerm} (hb : isTidDiv128Bias b = true) :
    b.eval env = some ((t - 128 : Nat) : ℤ) := by
  unfold isTidDiv128Bias at hb; split at hb
  · next u1 u2 =>
    simp only [Bool.and_eq_true] at hb
    have h_u1 := eval_isTidSub128 htx h1 h2 hb.1
    have h_u2 := eval_isTidSub128 htx h1 h2 hb.2
    change (SymTerm.eval env u1).bind (fun a =>
      ((((SymTerm.eval env u2).bind fun x => (SymTerm.eval env (.const 31)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) x)).bind
        fun y => (SymTerm.eval env (.const 25)).bind (Fn2.eval (.shr { basic := .u, width := .w32 }) y))).bind
      (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
    rw [h_u1, h_u2]
    simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hb

private theorem eval_isTidMod128 {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (h1 : 128 ≤ t) (h2 : t < 384)
    {m : SymTerm} (hm : isTidMod128 m = true) :
    m.eval env = some (((t - 128) % 128 : Nat) : ℤ) := by
  unfold isTidMod128 at hm; split at hm
  · next u b =>
    simp only [Bool.and_eq_true] at hm
    have hu := eval_isTidSub128 htx h1 h2 hm.1
    have hb := eval_isTidDiv128Bias htx h1 h2 hm.2
    have hand := u_bits_and_m128 (t - 128) (by omega)
    change (SymTerm.eval env u).bind (fun a =>
      ((SymTerm.eval env b).bind fun x => (SymTerm.eval env (.const 4294967168)).bind
        (Fn2.eval (.ibin .and { basic := .b, width := .w32 }) x)).bind
      (Fn2.eval (.ibin .sub { basic := .s, width := .w32 }) a)) = _
    rw [hu, hb]
    simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned, hand]
    split_ifs <;> omega
  · cases hm

private theorem eval_isTidMod128Div4Bias {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (h1 : 128 ≤ t) (h2 : t < 384)
    {b : SymTerm} (hb : isTidMod128Div4Bias b = true) :
    b.eval env = some (((t - 128) % 128 : Nat) : ℤ) := by
  unfold isTidMod128Div4Bias at hb; split at hb
  · next m1 m2 =>
    simp only [Bool.and_eq_true] at hb
    have hm1 := eval_isTidMod128 htx h1 h2 hb.1
    have hm2 := eval_isTidMod128 htx h1 h2 hb.2
    change (SymTerm.eval env m1).bind (fun a =>
      ((((SymTerm.eval env m2).bind fun x => (SymTerm.eval env (.const 31)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) x)).bind
        fun y => (SymTerm.eval env (.const 30)).bind (Fn2.eval (.shr { basic := .u, width := .w32 }) y))).bind
      (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
    rw [hm1, hm2]
    simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
    split_ifs <;> omega
  · cases hb

private theorem eval_isTidMod128Div4 {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (h1 : 128 ≤ t) (h2 : t < 384)
    {q : SymTerm} (hq : isTidMod128Div4 q = true) :
    q.eval env = some (((t - 128) % 128 / 4 : Nat) : ℤ) := by
  unfold isTidMod128Div4 at hq; split at hq
  · next b =>
    have hb := eval_isTidMod128Div4Bias htx h1 h2 hq
    change (SymTerm.eval env b).bind (fun a => (SymTerm.eval env (.const 2)).bind
      (Fn2.eval (.shr { basic := .s, width := .w32 }) a)) = _
    rw [hb]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
  · cases hq

private theorem eval_isRowInTile {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (h1 : 128 ≤ t) (h2 : t < 384)
    {r : SymTerm} (hr : isRowInTile r = true) :
    r.eval env = some (lseRowInTile t : ℤ) := by
  unfold isRowInTile at hr; split at hr
  · next p0 p1 p2 =>
    simp only [Bool.and_eq_true] at hr
    obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hr
    have ev0 : p0.eval env = some ((((t - 128) % 128 / 4) % 8 : Nat) : ℤ) := by
      unfold isRowPart0 at hp0; split at hp0
      · next q1 q2 q3 =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hp0
        obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hp0
        have eq1 := eval_isTidMod128Div4 htx h1 h2 hq1
        have eq2 := eval_isTidMod128Div4 htx h1 h2 hq2
        have eq3_sh : (SymTerm.app2 (.shr { basic := .s, width := .w32 }) q3 (.const 31)).eval env = some 0 := by
          rcases hq3 with hq3a | hq3b
          · have e3 := eval_isTidMod128Div4 htx h1 h2 hq3a
            change (SymTerm.eval env q3).bind (fun a => (SymTerm.eval env (.const 31)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) a)) = _
            rw [e3]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
          · have e3 := eval_isTidMod128Div4Bias htx h1 h2 hq3b
            change (SymTerm.eval env q3).bind (fun a => (SymTerm.eval env (.const 31)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) a)) = _
            rw [e3]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
        have hand := q_bits_and_m8 ((t - 128) % 128 / 4) (by omega)
        change (SymTerm.eval env q1).bind (fun a =>
          (((SymTerm.eval env q2).bind fun b =>
            ((SymTerm.eval env (.app2 (.shr { basic := .s, width := .w32 }) q3 (.const 31))).bind fun c =>
              (SymTerm.eval env (.const 29)).bind (Fn2.eval (.shr { basic := .u, width := .w32 }) c)).bind
            (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) b)).bind fun d =>
            (SymTerm.eval env (.const 4294967288)).bind (Fn2.eval (.ibin .and { basic := .b, width := .w32 }) d)).bind
          (Fn2.eval (.ibin .sub { basic := .s, width := .w32 }) a)) = _
        rw [eq1, eq2, eq3_sh]
        simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits,
          Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        rw [toSigned_w32_of_bounds (show 0 ≤ (((t - 128) % 128 / 4 : Nat) : ℤ) by omega) (by omega),
            show (0 : ℤ) / 2 ^ (min (29 : ℤ).toNat 32) = 0 by decide,
            show (0 : ℤ) % 2 ^ 32 = 0 by decide,
            show toSigned .w32 0 = 0 by decide, add_zero,
            Int.emod_eq_of_lt (show 0 ≤ (((t - 128) % 128 / 4 : Nat) : ℤ) by omega) (by omega), hand,
            Int.emod_eq_of_lt (show 0 ≤ (((t - 128) % 128 / 4 / 8 * 8 : Nat) : ℤ) by omega) (by omega),
            toSigned_w32_of_bounds (show 0 ≤ (((t - 128) % 128 / 4 / 8 * 8 : Nat) : ℤ) by omega) (by omega)]
        omega
      · cases hp0
    have ev1 : p1.eval env = some ((((t - 128) % 128 / 32) * 16 : Nat) : ℤ) := by
      unfold isRowPart1 at hp1; split at hp1
      · next m1 m2 =>
        simp only [Bool.and_eq_true] at hp1
        have em1 := eval_isTidMod128 htx h1 h2 hp1.1
        have em2 := eval_isTidMod128 htx h1 h2 hp1.2
        change ((((SymTerm.eval env m1).bind fun a =>
          (((SymTerm.eval env m2).bind fun x => (SymTerm.eval env (.const 31)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) x)).bind
            fun y => (SymTerm.eval env (.const 27)).bind (Fn2.eval (.shr { basic := .u, width := .w32 }) y)).bind
          (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)).bind fun z =>
          (SymTerm.eval env (.const 5)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) z)).bind fun w =>
          (SymTerm.eval env (.const 4)).bind (Fn2.eval (.shl { basic := .b, width := .w32 }) w)) = _
        rw [em1, em2]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
      · cases hp1
    have ev2 : p2.eval env = some ((((t - 128) / 128) * 64 : Nat) : ℤ) := by
      unfold isRowPart2 at hp2; split at hp2
      · next b1 b2 b3 =>
        simp only [Bool.and_eq_true] at hp2
        have eb1 := eval_isTidDiv128Bias htx h1 h2 hp2.1.1
        have eb2 := eval_isTidDiv128Bias htx h1 h2 hp2.1.2
        have eb3 := eval_isTidDiv128Bias htx h1 h2 hp2.2
        have hand := w_bits_and_67108862 ((t - 128) / 128) (by omega)
        change (((((SymTerm.eval env b1).bind fun a => (SymTerm.eval env (.const 7)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) a)).bind fun x =>
          ((((SymTerm.eval env b2).bind fun b => (SymTerm.eval env (.const 7)).bind (Fn2.eval (.shr { basic := .s, width := .w32 }) b)).bind fun y =>
            ((SymTerm.eval env b3).bind fun c => (SymTerm.eval env (.const 31)).bind (Fn2.eval (.shr { basic := .u, width := .w32 }) c)).bind
            (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) y)).bind fun z =>
            (SymTerm.eval env (.const 67108862)).bind (Fn2.eval (.ibin .and { basic := .b, width := .w32 }) z)).bind
          (Fn2.eval (.ibin .sub { basic := .s, width := .w32 }) x))).bind fun w =>
          (SymTerm.eval env (.const 6)).bind (Fn2.eval (.shl { basic := .b, width := .w32 }) w)) = _
        rw [eb1, eb2, eb3]
        simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits,
          Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        rw [toSigned_w32_of_bounds (show 0 ≤ ((t - 128 : Nat) : ℤ) by omega) (by omega),
            show min (7 : ℤ).toNat 32 = 7 by decide,
            show min (31 : ℤ).toNat 32 = 31 by decide,
            show min (6 : ℤ).toNat 32 = 6 by decide,
            show ((t - 128 : Nat) : ℤ) / 2 ^ 7 = (((t - 128) / 128 : Nat) : ℤ) by omega,
            show ((t - 128 : Nat) : ℤ) / 2 ^ 31 = 0 by omega,
            Int.emod_eq_of_lt (show 0 ≤ (((t - 128) / 128 : Nat) : ℤ) by omega) (by omega),
            show (0 : ℤ) % 2 ^ 32 = 0 by decide,
            toSigned_w32_of_bounds (show 0 ≤ (((t - 128) / 128 : Nat) : ℤ) by omega) (by omega),
            show toSigned .w32 0 = 0 by decide, add_zero,
            Int.emod_eq_of_lt (show 0 ≤ (((t - 128) / 128 : Nat) : ℤ) by omega) (by omega),
            hand]
        simp only [Nat.cast_zero, show (0 : ℤ) % 2 ^ 32 = 0 by decide,
          show toSigned .w32 0 = 0 by decide, sub_zero]
        omega
      · cases hp2
    change (((SymTerm.eval env p0).bind fun a => (SymTerm.eval env p1).bind (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)).bind
      fun b => (SymTerm.eval env p2).bind (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) b)) = _
    rw [ev0, ev1, ev2]
    simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned, lseRowInTile]
    split_ifs <;> omega
  · cases hr

private theorem eval_isTidColNe0_isSome {env : Var → Option ℤ} {t : Nat}
    (htx : env (.sreg .tidX) = some (t : ℤ)) (h1 : 128 ≤ t) (h2 : t < 384)
    {u : SymTerm} (hu : isTidColNe0 u = true) :
    ∃ v, u.eval env = some v := by
  unfold isTidColNe0 at hu; split at hu
  · next m =>
    have em := eval_isTidMod128 htx h1 h2 hu
    change ∃ v, (((SymTerm.eval env m).bind fun a => (SymTerm.eval env (.const 3)).bind
      (Fn2.eval (.ibin .and { basic := .b, width := .w32 }) a)).bind fun b =>
      (SymTerm.eval env (.const 0)).bind (Fn2.eval (.setp .ne { basic := .s, width := .w32 }) b)) = some v
    rw [em]; simp [SymTerm.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, Width.bits, toSigned]
  · cases hu

/-! ## 4. Loop 285 Validity Lemma & Main Concrete Multi-CTA `SGridStep*` Theorem -/

set_option maxHeartbeats 2000000 in
private theorem valid_l285
    {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (F₀ : ConcretePreFacts L sz₀)
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    (hcta_tmaps : Lcta.tmaps = L.tmaps)
    {cid : Dim3} {tidVal : Nat} (htid_lt : tidVal < 384)
    (hcx_lt : cid.x < L.nctaid.x) (hgx_lt31 : L.nctaid.x < 2 ^ 31) (hcx_lt31 : cid.x < 2 ^ 31)
    {env : Var → Option ℤ}
    (htx_env : env (.sreg .tidX) = some (tidVal : ℤ))
    (hcx_env : env (.sreg .ctaidX) = some (cid.x : ℤ))
    (hnx_env : env (.sreg .nctaidX) = some (L.nctaid.x : ℤ))
    (hp1608 : env (.param 1608 .w32) = some (paramInt L 1608 .w32))
    (hp1792 : env (.param 1792 .w64) = some (paramInt L 1792 .w64))
    (hp1840 : env (.param 1840 .w64) = some (paramInt L 1840 .w64))
    (hp1848 : env (.param 1848 .w64) = some (paramInt L 1848 .w64))
    (hp2276 : env (.param 2276 .w32) = some (paramInt L 2276 .w32))
    (hp2280 : env (.param 2280 .w32) = some (paramInt L 2280 .w32))
    (hp2284 : env (.param 2284 .w32) = some (paramInt L 2284 .w32))
    (hp2288 : env (.param 2288 .w32) = some (paramInt L 2288 .w32))
    (hp2292 : env (.param 2292 .w32) = some (paramInt L 2292 .w32))
    (hp2296 : env (.param 2296 .w32) = some (paramInt L 2296 .w32))
    (hp2300 : env (.param 2300 .w32) = some (paramInt L 2300 .w32))
    {vc1 : SymLoopVCExt} (hvc1_chk : checkL285 vc1 = true) :
    SymLoopVCExt.Valid env Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) vc1 := by
  obtain ⟨entryRegs, tInv, bodyRegs, tCond, ops285, rfl, htInv, htCond, hent8920, hbod8920, hops285⟩ := checkL285_elim hvc1_chk
  unfold SymLoopVCExt.Valid
  intro hpc285
  have hgd_tot := hpc285 _ List.mem_cons_self
  have hgd_wg := hpc285 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hcx_lt_tot : (cid.x : ℤ) < paramInt L 2276 .w32 := by
    by_contra hge
    apply hgd_tot
    have hsp : (SymTerm.app2 (.setp .ge { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.var (.param 2276 .w32))).eval env = some 1 := by
      simp [SymTerm.eval, hcx_env, hp2276, Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]
      have := F₀.htotal_r; have := hcx_lt31; split_ifs <;> omega
    change (SymTerm.eval env (.app2 (.setp .ge { basic := .s, width := .w32 }) (.var (.sreg .ctaidX)) (.var (.param 2276 .w32)))).bind
      (Fn1.evalIn env .pnot) = some 0
    rw [hsp]; rfl
  have htid_ge128 : 128 ≤ tidVal := by
    by_contra hlt
    apply hgd_wg
    have hsp : (SymTerm.app2 (.setp .eq { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0)).eval env = some 1 := by
      simp [SymTerm.eval, htx_env, Fn2.eval, Cmp.eval, ITy.read, Width.bits, toSigned]
      split_ifs <;> omega
    change (SymTerm.eval env (.app2 (.setp .eq { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .u, width := .w32 }) (.var (.sreg .tidX)) (.const 7)) (.const 0))).bind
      (Fn1.evalIn env .pnot) = some 0
    rw [hsp]; rfl
  let Inv285 : Nat → Prop := fun k => (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32
  refine ⟨Inv285, by dsimp [Inv285]; omega, ?_, ?_⟩
  · -- Entry condition for r8920
    intro τ idx tI hlk z hz
    dsimp only [List.lookup] at hlk
    by_cases hkey : ((tyCode τ, idx) == (3, 8920)) = true
    · rw [hkey] at hlk; dsimp only at hlk
      simp only [beq_iff_eq] at hkey
      injection hlk with htI; subst htI
      have hτ : τ = .bits .w32 ∧ idx = 8920 := by
        cases τ with
        | pred => simp [tyCode] at hkey
        | bits w => cases w <;> simp [tyCode] at hkey; exact ⟨rfl, hkey⟩
      obtain ⟨rfl, rfl⟩ := hτ
      split at hent8920
      · rename_i heq_er; rw [heq_er]
        unfold isTileTerm at htInv; split at htInv
        · simp [SymTerm.eval, updEnv, hcx_env, hnx_env, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned] at hz ⊢
          split_ifs at hz <;> omega
        · cases htInv
      · cases hent8920
    · have hkf : ((tyCode τ, idx) == (3, 8920)) = false := by
        cases hb : ((tyCode τ, idx) == (3, 8920)) <;> simp_all
      rw [hkf] at hlk; cases hlk
  · -- Step for iteration `k`
    intro k hInvk
    dsimp only [Inv285] at hInvk
    let envK := updEnv env (.iter 2) (some (k : ℤ))
    have hK_agree : ∀ v, v ≠ .iter 2 → envK v = env v := fun v hv => by simp [envK, updEnv, hv]
    have hK_p : ∀ {off w z}, env (.param off w) = some z → envK (.param off w) = some z :=
      fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
    have hK_sr : ∀ {sr z}, env (.sreg sr) = some z → envK (.sreg sr) = some z :=
      fun h => by rw [hK_agree _ (by intro hc; cases hc)]; exact h
    set tileIdx : ℤ := (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ)
    have htile_nn : 0 ≤ tileIdx := by dsimp [tileIdx]; positivity
    have htile_lt31 : tileIdx < 2 ^ 31 := by have := F₀.htotal_r; omega
    have hM_pos : 0 < paramInt L 2280 .w32 := by
      by_contra hle; have h0 : paramInt L 2280 .w32 = 0 := by have := F₀.hm_block_r; omega
      have := F₀.htotal_eq; rw [h0] at this; omega
    have hH_pos : 0 < paramInt L 2292 .w32 := by
      by_contra hle; have h0 : paramInt L 2292 .w32 = 0 := by have := F₀.hhead_r; omega
      have := F₀.htotal_eq; rw [h0] at this; omega
    have hB_pos : 0 < paramInt L 20 .w32 := by
      by_contra hle; have h0 : paramInt L 20 .w32 = 0 := by have := F₀.hB_r; omega
      have := F₀.htotal_eq; rw [h0] at this; omega
    have hdec := persistent_tile_decode hM_pos hH_pos htile_nn (by rw [← F₀.htotal_eq]; exact hInvk)
    have hev_tile : ∀ u, isTileTerm u = true → u.eval envK = some tileIdx := by
      intro u hu; unfold isTileTerm at hu; split at hu
      · have hk31 : (k : ℤ) < 2 ^ 31 := by have := F₀.hgx_pos; nlinarith
        have hkl31 : (k : ℤ) * (L.nctaid.x : ℤ) < 2 ^ 31 := by omega
        simp [SymTerm.eval, envK, updEnv, hcx_env, hnx_env, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned, tileIdx]
        split_ifs <;> omega
      · cases hu
    have hev_divM : ∀ u, isDivM u = true → u.eval envK = some (tileIdx / paramInt L 2280 .w32) := by
      intro u hu; unfold isDivM at hu; split at hu
      · next t1 t2 =>
        simp only [Bool.and_eq_true] at hu
        have ht1 := hev_tile t1 hu.1; have ht2 := hev_tile t2 hu.2
        have h2280 := hK_p hp2280; have h2284 := hK_p hp2284; have h2288 := hK_p hp2288
        have hfd := F₀.hfd_mblock tileIdx htile_nn htile_lt31 hM_pos
        change ((SymTerm.eval envK (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2280 .w32)) (.const 1))).bind
          fun c => if c = 1 then SymTerm.eval envK t1 else SymTerm.eval envK _) = _
        by_cases hM1 : paramInt L 2280 .w32 = 1
        · have hceq : (SymTerm.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2280 .w32)) (.const 1)).eval envK = some 1 := by
            simp [SymTerm.eval, h2280, hM1, Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]
          rw [hceq]; simp [ht1, hM1]
        · have hceq : (SymTerm.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2280 .w32)) (.const 1)).eval envK = some 0 := by
            simp [SymTerm.eval, h2280, Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]
            have := F₀.hm_block_r; split_ifs <;> omega
          rw [hceq]; simp only [Option.bind_some, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
          change (((SymTerm.eval envK t2).bind fun a => (SymTerm.eval envK (.var (.param 2284 .w32))).bind
            (Fn2.eval (.ibin .mulHi { basic := .u, width := .w32 }) a)).bind fun b =>
            (SymTerm.eval envK (.var (.param 2288 .w32))).bind
            (Fn2.eval (.shr { basic := .u, width := .w32 }) b)) = _
          rw [ht2, show SymTerm.eval envK (.var (.param 2284 .w32)) = some (paramInt L 2284 .w32) from h2284,
              show SymTerm.eval envK (.var (.param 2288 .w32)) = some (paramInt L 2288 .w32) from h2288]
          simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
          simp only [hM1, ↓reduceIte] at hfd
          have hsh_lt : (paramInt L 2288 .w32).toNat ≤ 32 := by
            by_contra hgt
            have hbig : 2 ^ 32 ≤ 2 ^ (paramInt L 2288 .w32).toNat := Nat.pow_le_pow_right (by decide) (by omega)
            have hbigZ : (2 : ℤ) ^ 32 ≤ (2 : ℤ) ^ (paramInt L 2288 .w32).toNat := by exact_mod_cast hbig
            have hfdM := F₀.hfd_mblock (paramInt L 2280 .w32) F₀.hm_block_r.1 F₀.hm_block_r.2 hM_pos
            simp only [hM1, ↓reduceIte, Int.ediv_self (by omega : paramInt L 2280 .w32 ≠ 0)] at hfdM
            have hMprod : paramInt L 2280 .w32 * paramInt L 2284 .w32 / 2 ^ 32 < 2 ^ 31 :=
              Int.ediv_lt_of_lt_mul (by decide) (by have := F₀.hm_block_r; have := F₀.hp2284_r; nlinarith)
            have hM0 : (paramInt L 2280 .w32 * paramInt L 2284 .w32 / 2 ^ 32) / 2 ^ (paramInt L 2288 .w32).toNat = 0 :=
              Int.ediv_eq_zero_of_lt (Int.ediv_nonneg (mul_nonneg F₀.hm_block_r.1 F₀.hp2284_r.1) (by decide))
                (lt_of_lt_of_le (show _ < (2 : ℤ) ^ 32 by omega) hbigZ)
            omega
          rw [Nat.min_eq_left hsh_lt]
          have hhi_nn : 0 ≤ tileIdx * paramInt L 2284 .w32 / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg htile_nn F₀.hp2284_r.1) (by decide)
          have hhi_lt : tileIdx * paramInt L 2284 .w32 / 2 ^ 32 < 2 ^ 32 :=
            Int.ediv_lt_of_lt_mul (by decide) (by have := F₀.hp2284_r; nlinarith)
          rw [Int.emod_eq_of_lt hhi_nn hhi_lt, hfd]
          have hq_nn : 0 ≤ tileIdx / paramInt L 2280 .w32 := Int.ediv_nonneg htile_nn (by omega)
          have hq_lt : tileIdx / paramInt L 2280 .w32 < 2 ^ 32 := by
            have hre := Int.emod_add_mul_ediv tileIdx (paramInt L 2280 .w32)
            have hrm := Int.emod_nonneg tileIdx (by omega : paramInt L 2280 .w32 ≠ 0)
            nlinarith
          exact Int.emod_eq_of_lt hq_nn hq_lt
      · cases hu
    have hev_mBlock : ∀ u, isMBlock u = true → u.eval envK = some (tileIdx % paramInt L 2280 .w32) := by
      intro u hu; unfold isMBlock at hu; split at hu
      · next t q =>
        simp only [Bool.and_eq_true] at hu
        have ht := hev_tile t hu.1; have hq := hev_divM q hu.2
        have h2280 := hK_p hp2280
        change (SymTerm.eval envK t).bind (fun a =>
          ((SymTerm.eval envK (.var (.param 2280 .w32))).bind fun b =>
            (SymTerm.eval envK q).bind (Fn2.eval (.ibin .mulLo { basic := .s, width := .w32 }) b)).bind
          (Fn2.eval (.ibin .sub { basic := .s, width := .w32 }) a)) = _
        rw [ht, hq, show SymTerm.eval envK (.var (.param 2280 .w32)) = some (paramInt L 2280 .w32) from h2280]
        simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        have hre := Int.emod_add_mul_ediv tileIdx (paramInt L 2280 .w32)
        have hrm := Int.emod_nonneg tileIdx (by omega : paramInt L 2280 .w32 ≠ 0)
        have hq_nn : 0 ≤ tileIdx / paramInt L 2280 .w32 := Int.ediv_nonneg htile_nn (by omega)
        have hq_lt31 : tileIdx / paramInt L 2280 .w32 < 2 ^ 31 := by nlinarith
        have hm_lt31 : paramInt L 2280 .w32 * (tileIdx / paramInt L 2280 .w32) < 2 ^ 31 := by omega
        have hm_nn : 0 ≤ paramInt L 2280 .w32 * (tileIdx / paramInt L 2280 .w32) := mul_nonneg (by omega) hq_nn
        rw [toSigned_w32_of_bounds F₀.hm_block_r.1 F₀.hm_block_r.2,
            toSigned_w32_of_bounds hq_nn hq_lt31,
            Int.emod_eq_of_lt hm_nn (by omega),
            toSigned_w32_of_bounds htile_nn htile_lt31,
            toSigned_w32_of_bounds hm_nn hm_lt31]
        have hsub : tileIdx - paramInt L 2280 .w32 * (tileIdx / paramInt L 2280 .w32) = tileIdx % paramInt L 2280 .w32 := by omega
        rw [hsub]; exact Int.emod_eq_of_lt hdec.1 (by have := F₀.hm_block_r; omega)
      · cases hu
    have hev_bidb : ∀ u, isBidb u = true → u.eval envK = some (tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32) := by
      intro u hu; unfold isBidb at hu; split at hu
      · next q1 q2 =>
        simp only [Bool.and_eq_true] at hu
        have hq1 := hev_divM q1 hu.1; have hq2 := hev_divM q2 hu.2
        have h2292 := hK_p hp2292; have h2296 := hK_p hp2296; have h2300 := hK_p hp2300
        set qM := tileIdx / paramInt L 2280 .w32
        have hqM_nn : 0 ≤ qM := Int.ediv_nonneg htile_nn (by omega)
        have hqM_lt31 : qM < 2 ^ 31 := by
          have hre := Int.emod_add_mul_ediv tileIdx (paramInt L 2280 .w32)
          have hrm := Int.emod_nonneg tileIdx (by omega : paramInt L 2280 .w32 ≠ 0)
          nlinarith
        have hfd := F₀.hfd_head qM hqM_nn hqM_lt31 hH_pos
        change ((SymTerm.eval envK (.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2292 .w32)) (.const 1))).bind
          fun c => if c = 1 then SymTerm.eval envK q1 else SymTerm.eval envK _) = _
        by_cases hH1 : paramInt L 2292 .w32 = 1
        · have hceq : (SymTerm.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2292 .w32)) (.const 1)).eval envK = some 1 := by
            simp [SymTerm.eval, h2292, hH1, Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]
          rw [hceq]; simp [hq1, hH1]
        · have hceq : (SymTerm.app2 (.setp .eq { basic := .s, width := .w32 }) (.var (.param 2292 .w32)) (.const 1)).eval envK = some 0 := by
            simp [SymTerm.eval, h2292, Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]
            have := F₀.hhead_r; split_ifs <;> omega
          rw [hceq]; simp only [Option.bind_some, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte]
          change (((SymTerm.eval envK q2).bind fun a => (SymTerm.eval envK (.var (.param 2296 .w32))).bind
            (Fn2.eval (.ibin .mulHi { basic := .u, width := .w32 }) a)).bind fun b =>
            (SymTerm.eval envK (.var (.param 2300 .w32))).bind
            (Fn2.eval (.shr { basic := .u, width := .w32 }) b)) = _
          rw [hq2, show SymTerm.eval envK (.var (.param 2296 .w32)) = some (paramInt L 2296 .w32) from h2296,
              show SymTerm.eval envK (.var (.param 2300 .w32)) = some (paramInt L 2300 .w32) from h2300]
          simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
          simp only [hH1, ↓reduceIte] at hfd
          have hsh_lt : (paramInt L 2300 .w32).toNat ≤ 32 := by
            by_contra hgt
            have hbig : 2 ^ 32 ≤ 2 ^ (paramInt L 2300 .w32).toNat := Nat.pow_le_pow_right (by decide) (by omega)
            have hbigZ : (2 : ℤ) ^ 32 ≤ (2 : ℤ) ^ (paramInt L 2300 .w32).toNat := by exact_mod_cast hbig
            have hfdH := F₀.hfd_head (paramInt L 2292 .w32) F₀.hhead_r.1 F₀.hhead_r.2 hH_pos
            simp only [hH1, ↓reduceIte, Int.ediv_self (by omega : paramInt L 2292 .w32 ≠ 0)] at hfdH
            have hHprod : paramInt L 2292 .w32 * paramInt L 2296 .w32 / 2 ^ 32 < 2 ^ 31 :=
              Int.ediv_lt_of_lt_mul (by decide) (by have := F₀.hhead_r; have := F₀.hp2296_r; nlinarith)
            have hH0 : (paramInt L 2292 .w32 * paramInt L 2296 .w32 / 2 ^ 32) / 2 ^ (paramInt L 2300 .w32).toNat = 0 :=
              Int.ediv_eq_zero_of_lt (Int.ediv_nonneg (mul_nonneg F₀.hhead_r.1 F₀.hp2296_r.1) (by decide))
                (lt_of_lt_of_le (show _ < (2 : ℤ) ^ 32 by omega) hbigZ)
            omega
          rw [Nat.min_eq_left hsh_lt]
          have hhi_nn : 0 ≤ qM * paramInt L 2296 .w32 / 2 ^ 32 := Int.ediv_nonneg (mul_nonneg hqM_nn F₀.hp2296_r.1) (by decide)
          have hhi_lt : qM * paramInt L 2296 .w32 / 2 ^ 32 < 2 ^ 32 :=
            Int.ediv_lt_of_lt_mul (by decide) (by have := F₀.hp2296_r; nlinarith)
          rw [Int.emod_eq_of_lt hhi_nn hhi_lt, hfd]
          exact Int.emod_eq_of_lt hdec.2.2.2.2.1 (by have := F₀.hB_r; omega)
      · cases hu
    have hev_bidh : ∀ u, isBidh u = true → u.eval envK = some (tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32) := by
      intro u hu; unfold isBidh at hu; split at hu
      · next q b =>
        simp only [Bool.and_eq_true] at hu
        have hq := hev_divM q hu.1; have hb := hev_bidb b hu.2
        have h2292 := hK_p hp2292
        change (SymTerm.eval envK q).bind (fun a =>
          ((SymTerm.eval envK (.var (.param 2292 .w32))).bind fun x =>
            (SymTerm.eval envK b).bind (Fn2.eval (.ibin .mulLo { basic := .s, width := .w32 }) x)).bind
          (Fn2.eval (.ibin .sub { basic := .s, width := .w32 }) a)) = _
        rw [hq, hb, show SymTerm.eval envK (.var (.param 2292 .w32)) = some (paramInt L 2292 .w32) from h2292]
        simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        set qM := tileIdx / paramInt L 2280 .w32
        have hqM_nn : 0 ≤ qM := Int.ediv_nonneg htile_nn (by omega)
        have hqM_lt31 : qM < 2 ^ 31 := by
          have hre := Int.emod_add_mul_ediv tileIdx (paramInt L 2280 .w32)
          have hrm := Int.emod_nonneg tileIdx (by omega : paramInt L 2280 .w32 ≠ 0)
          nlinarith
        have hre := Int.emod_add_mul_ediv qM (paramInt L 2292 .w32)
        have hb_lt31 : qM / paramInt L 2292 .w32 < 2 ^ 31 := by have := F₀.hB_r; omega
        have hm_lt31 : paramInt L 2292 .w32 * (qM / paramInt L 2292 .w32) < 2 ^ 31 := by omega
        have hm_nn : 0 ≤ paramInt L 2292 .w32 * (qM / paramInt L 2292 .w32) := mul_nonneg (by omega) hdec.2.2.2.2.1
        rw [toSigned_w32_of_bounds F₀.hhead_r.1 F₀.hhead_r.2,
            toSigned_w32_of_bounds hdec.2.2.2.2.1 hb_lt31,
            Int.emod_eq_of_lt hm_nn (by omega),
            toSigned_w32_of_bounds hqM_nn hqM_lt31,
            toSigned_w32_of_bounds hm_nn hm_lt31]
        have hsub : qM - paramInt L 2292 .w32 * (qM / paramInt L 2292 .w32) = qM % paramInt L 2292 .w32 := by omega
        rw [hsub]; exact Int.emod_eq_of_lt hdec.2.2.1 (by have := F₀.hhead_r; omega)
      · cases hu
    have hev_lseBase : ∀ u, isLseBase u = true →
        u.eval envK = some ((paramInt L 1792 .w64 +
          ((tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32) * signedBits .w64 (paramInt L 1848 .w64) +
           (tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32) * signedBits .w64 (paramInt L 1840 .w64) +
           ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128)) * 4) % 2 ^ 64) := by
      intro u hu; unfold isLseBase at hu; split at hu
      · next bidb bidh rowAddr mb =>
        simp only [Bool.and_eq_true] at hu
        obtain ⟨⟨⟨hbb, hbh⟩, hmb⟩, hrow⟩ := hu
        have evB := hev_bidb bidb hbb
        have evH := hev_bidh bidh hbh
        have evM := hev_mBlock mb hmb
        have evR := eval_isRowInTile (hK_sr htx_env) htid_ge128 htid_lt hrow
        have hrow_le := lseRowInTile_le tidVal htid_ge128 htid_lt
        have hmb_lt : tileIdx % paramInt L 2280 .w32 < (paramInt L 1608 .w32 + 127) / 128 := by rw [← F₀.hm_block]; exact hdec.2.1
        have hrow_tot_lt31 : (lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 < 2 ^ 31 := by
          have := F₀.hseqq_lt31; omega
        have hrow_tot_ev : (SymTerm.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .add { basic := .s, width := .w32 }) rowAddr (.app2 (.shl { basic := .b, width := .w32 }) mb (.const 7)))).eval envK =
            some ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128) := by
          have hsh : (SymTerm.app2 (.shl { basic := .b, width := .w32 }) mb (.const 7)).eval envK =
              some ((tileIdx % paramInt L 2280 .w32) * 128) := by
            change (SymTerm.eval envK mb).bind (fun a => (SymTerm.eval envK (.const 7)).bind (Fn2.eval (.shl { basic := .b, width := .w32 }) a)) = _
            rw [evM]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]; omega
          have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) rowAddr (.app2 (.shl { basic := .b, width := .w32 }) mb (.const 7))).eval envK =
              some ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128) := by
            change (SymTerm.eval envK rowAddr).bind (fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
            rw [evR, hsh]; simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; split_ifs <;> omega
          change (SymTerm.eval envK _).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
          rw [hadd]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; split_ifs <;> omega
        have hb_mul : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 1848 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) bidb)).eval envK =
            some ((signedBits .w64 (paramInt L 1848 .w64) * (tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32)) % 2 ^ 64) := by
          have hcb : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) bidb).eval envK = some (tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32) := by
            change (SymTerm.eval envK bidb).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
            rw [evB]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; have := F₀.hB_r; split_ifs <;> omega
          change (SymTerm.eval envK (.var (.param 1848 .w64))).bind (fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) a)) = _
          rw [show SymTerm.eval envK (.var (.param 1848 .w64)) = some (paramInt L 1848 .w64) from hK_p hp1848, hcb]
          simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned_w64_eq_signedBits F₀.hp1848_rng.1 F₀.hp1848_rng.2]
          rw [toSigned_w64_of_bounds hdec.2.2.2.2.1 (by have := F₀.hB_r; omega)]
        have hh_mul : (SymTerm.app2 (.ibin .mulLo { basic := .s, width := .w64 }) (.var (.param 1840 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) bidh)).eval envK =
            some ((signedBits .w64 (paramInt L 1840 .w64) * (tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32)) % 2 ^ 64) := by
          have hch : (SymTerm.app1 (.cvt true .w32 true .w64 .w64) bidh).eval envK = some (tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32) := by
            change (SymTerm.eval envK bidh).bind (Fn1.evalIn envK (.cvt true .w32 true .w64 .w64)) = _
            rw [evH]; simp [Fn1.evalIn, Fn1.eval, toSigned, Width.bits]; have := F₀.hhead_r; split_ifs <;> omega
          change (SymTerm.eval envK (.var (.param 1840 .w64))).bind (fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .mulLo { basic := .s, width := .w64 }) a)) = _
          rw [show SymTerm.eval envK (.var (.param 1840 .w64)) = some (paramInt L 1840 .w64) from hK_p hp1840, hch]
          simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned_w64_eq_signedBits F₀.hp1840_rng.1 F₀.hp1840_rng.2]
          rw [toSigned_w64_of_bounds hdec.2.2.1 (by have := F₀.hhead_r; omega)]
        change (SymTerm.eval envK (.var (.param 1792 .w64))).bind (fun b0 =>
          ((((SymTerm.eval envK _).bind fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) a)).bind
            fun x => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) x)).bind
            fun s0 => (SymTerm.eval envK (.const 2)).bind (Fn2.eval (.shl { basic := .b, width := .w64 }) s0)).bind
          (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) b0)) = _
        rw [show SymTerm.eval envK (.var (.param 1792 .w64)) = some (paramInt L 1792 .w64) from hK_p hp1792, hb_mul, hh_mul, hrow_tot_ev]
        simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits,
          Option.map_some, Option.some.injEq, ↓reduceIte,
          show min (2 : ℤ).toNat 64 = 2 by decide, show (2 : ℤ) ^ 2 = 4 by decide]
        rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
        rw [add_toSigned_w64_mod _ _ (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide)) (by omega) (by omega)]
        rw [add_toSigned_w64_mod _ _ F₀.hp1792_rng.1 F₀.hp1792_rng.2 (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))]
        rw [emod_lse_3]
        congr 1; ring
      · cases hu
    refine ⟨envK, fun v hv => hK_agree v (hv 2 List.mem_cons_self), by simp [envK, updEnv],
      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
    · -- All 4 ops in Loop 285: 2 `TMASTORE`s (`O`, tmap `1984`) + 2 `MEMSTORE`s (`LSE`)
      intro op hop_mem
      have hop := hops285 op hop_mem
      unfold checkL285Op at hop
      split at hop
      · -- 5D TMA store to `O` (tmap `1984`)
        next s pc cs _ =>
        simp only [beq_iff_eq] at hop
        intro _
        refine ⟨1984, rfl, fun xs hxs _ mO hmO hwf hdim => ?_⟩
        rw [hcta_tmaps] at hmO; change L.tmaps 1984 = some mO at hmO
        obtain ⟨m0, s0, s1, s2, s3, pO0, st00, st20, st30, htf0, hbox0, _⟩ := F₀.htmaO
        have hmeq : mO = m0 := by rw [htf0.htmap] at hmO; exact Option.some.inj hmO.symm
        subst mO
        refine ⟨by rw [htf0.helem]; decide, fun idx hidx a hpl => ?_⟩
        have hxs5 : xs.length = 5 := by omega
        rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at hxs5
        have hp5 := place_fst_eq_5d htf0.hdims htf0.hstr hbox0 hpl
        have hbase16 : m0.base % 16 = 0 := hBase16 1984 m0 htf0.htmap
        have ha_even : a % m0.elem.bytes = 0 := by
          rw [htf0.helem]; change a % 2 = 0
          rw [hp5.2.2.2.2.2.2.2.2.2.2, htf0.helem]
          exact tma5_addr_even m0.base _ _ _ _ _ s0 s1 s2 s3 hbase16 htf0.hs0m htf0.hs1m htf0.hs2m htf0.hs3m
        refine ⟨Or.inl ⟨htf0.helem, fun sz' s' i' hpre' => ?_⟩, ha_even⟩
        have F' := extract_pre_facts hC hT hdescs hpre'
        obtain ⟨m', s0', s1', s2', s3', pO', st0', st2', st3', htf', _, hpO', hst0', hst2', hst3', hbase', hs0', hs1', hs2'⟩ := F'.htmaO
        have hmeq' : m' = m0 := Option.some.inj (htf'.htmap.symm.trans htf0.htmap)
        subst m'
        have hdeq : [sz'.Dv, (paramInt L 1608 .w32).toNat, sz'.Hk * sz'.G, sz'.B, 1] =
            [sz₀.Dv, (paramInt L 1608 .w32).toNat, sz₀.Hk * sz₀.G, sz₀.B, 1] := htf'.hdims.symm.trans htf0.hdims
        have hseq : [s0', s1', s2', s3'] = [s0, s1, s2, s3] := htf'.hstr.symm.trans htf0.hstr
        simp only [List.cons.injEq, and_true] at hdeq hseq
        obtain ⟨hdv_eq, _, hh_eq, hb_eq⟩ := hdeq
        obtain ⟨hs0e, hs1e, hs2e, hs3e⟩ := hseq
        subst s0' s1' s2' s3'
        set c0 := (x0 + ((idx % 64 : Nat) : ℤ)).toNat
        set c1 := (x1 + ((idx / 64 % 128 : Nat) : ℤ)).toNat
        set c2 := (x2 + ((idx / 64 / 128 % 1 : Nat) : ℤ)).toNat
        set c3 := (x3 + ((idx / 64 / 128 / 1 % 1 : Nat) : ℤ)).toNat
        set c4 := (x4 + ((idx / 64 / 128 / 1 / 1 % 1 : Nat) : ℤ)).toNat
        have hc0 : c0 < sz'.Dv := by omega
        have hc1 : c1 < sz'.seqlen_q ⟨c3, by omega⟩ := by
          have := F'.hseqq_eq ⟨c3, by omega⟩; have := F'.hseqq_nn; omega
        have hc2 : c2 < sz'.Hk * sz'.G := by omega
        have hc3 : c3 < sz'.B := by omega
        have hc4 : c4 = 0 := by omega
        have hoc := outputCell_O (M₀ := M₀) F' hpO' hst0' hst2' hst3' hc3 hc2 hc1 hc0
        have ha_eq : (a : ℤ) = pO' + ((c3 : ℤ) * signedBits .w64 st3' + (c1 : ℤ) * signedBits .w64 st0' +
            (c2 : ℤ) * signedBits .w64 st2' + (c0 : ℤ)) * 2 := by
          rw [hp5.2.2.2.2.2.2.2.2.2.2, htf0.helem, hc4]
          change ((m0.base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2 + 0 * s3) : Nat) : ℤ) = _
          push_cast; rw [hbase', ← hs0', ← hs1', ← hs2']
          have h0m : (s0 : ℤ) / 2 * 2 = (s0 : ℤ) := by have := htf0.hs0m; omega
          have h1m : (s1 : ℤ) / 2 * 2 = (s1 : ℤ) := by have := htf0.hs1m; omega
          have h2m : (s2 : ℤ) / 2 * 2 = (s2 : ℤ) := by have := htf0.hs2m; omega
          nlinarith
        rw [ha_eq]; exact hoc
      · -- Scalar `st.global` to `LSE` (sites `2897` or `2902`)
        next s pc0 pcTail addr =>
        have hfinish_lse : ∀ (rAdd : Nat) (rowT mbT tidCond : SymTerm),
            rAdd = 0 ∨ rAdd = 8 →
            isTidColNe0 tidCond = true → isRowInTile rowT = true → isMBlock mbT = true →
            pc0 = (if rAdd = 0 then
              .app1 .pnot (.app2 (.pbin .or) tidCond
                (.app2 (.setp .ge { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 }) rowT (.app2 (.shl { basic := .b, width := .w32 }) mbT (.const 7)))
                  (.var (.param 1608 .w32))))
              else
              .app1 .pnot (.app2 (.pbin .or) tidCond
                (.app2 (.setp .ge { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 })
                    (.app2 (.ibin .add { basic := .s, width := .w32 }) rowT (.app2 (.shl { basic := .b, width := .w32 }) mbT (.const 7)))
                    (.const 8))
                  (.var (.param 1608 .w32))))) →
            addr.eval envK = some ((paramInt L 1792 .w64 +
              ((tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32) * signedBits .w64 (paramInt L 1848 .w64) +
               (tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32) * signedBits .w64 (paramInt L 1840 .w64) +
               ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 + (rAdd : ℤ))) * 4) % 2 ^ 64) →
            pcHolds envK (pc0 :: pcTail) →
            Width.w32.bytes ≤ 8 ∧ ∃ pZ, addr.eval envK = some pZ ∧
              ∀ j < 1, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
          intro rAdd rowT mbT tidCond hrAdd htc hrT hmbT hpc0_eq haddr_ev hpc_op
          have hgd := hpc_op _ List.mem_cons_self
          have ⟨vtc, hvtc⟩ := eval_isTidColNe0_isSome (hK_sr htx_env) htid_ge128 htid_lt htc
          have evR := eval_isRowInTile (hK_sr htx_env) htid_ge128 htid_lt hrT
          have evM := hev_mBlock mbT hmbT
          have hrow_le := lseRowInTile_le tidVal htid_ge128 htid_lt
          have hmb_lt : tileIdx % paramInt L 2280 .w32 < (paramInt L 1608 .w32 + 127) / 128 := by rw [← F₀.hm_block]; exact hdec.2.1
          have hq_lt : (lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 + (rAdd : ℤ) < paramInt L 1608 .w32 := by
            by_contra hge
            have hsh : (SymTerm.app2 (.shl { basic := .b, width := .w32 }) mbT (.const 7)).eval envK = some ((tileIdx % paramInt L 2280 .w32) * 128) := by
              change (SymTerm.eval envK mbT).bind (fun a => (SymTerm.eval envK (.const 7)).bind (Fn2.eval (.shl { basic := .b, width := .w32 }) a)) = _
              rw [evM]; simp [SymTerm.eval, Fn2.eval, ITy.read, Width.bits]; have := F₀.hseqq_lt31; omega
            have hadd0 : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) rowT (.app2 (.shl { basic := .b, width := .w32 }) mbT (.const 7))).eval envK =
                some ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128) := by
              change (SymTerm.eval envK rowT).bind (fun a => (SymTerm.eval envK _).bind (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
              rw [evR, hsh]; simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; have := F₀.hseqq_lt31; split_ifs <;> omega
            rcases hrAdd with rfl | rfl
            · rw [hpc0_eq] at hgd; simp only [↓reduceIte] at hgd
              apply hgd
              have hsp : (SymTerm.app2 (.setp .ge { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 }) rowT (.app2 (.shl { basic := .b, width := .w32 }) mbT (.const 7)))
                  (.var (.param 1608 .w32))).eval envK = some 1 := by
                change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK (.var (.param 1608 .w32))).bind (Fn2.eval (.setp .ge { basic := .s, width := .w32 }) a)) = _
                rw [hadd0, show SymTerm.eval envK (.var (.param 1608 .w32)) = some (paramInt L 1608 .w32) from hK_p hp1608]
                simp [Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]; have := F₀.hseqq_lt31; have := F₀.hseqq_nn; split_ifs <;> omega
              change ((SymTerm.eval envK tidCond).bind fun a => (SymTerm.eval envK _).bind (Fn2.eval (.pbin .or) a)).bind (Fn1.evalIn envK .pnot) = some 0
              rw [hvtc, hsp]; simp [Fn2.eval, Fn1.evalIn, Fn1.eval]
            · rw [hpc0_eq] at hgd; simp only [show (8 : Nat) ≠ 0 by decide, ↓reduceIte] at hgd
              apply hgd
              have hadd8 : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 }) rowT (.app2 (.shl { basic := .b, width := .w32 }) mbT (.const 7))) (.const 8)).eval envK =
                  some ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 + 8) := by
                change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK (.const 8)).bind (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
                rw [hadd0]; simp [SymTerm.eval, Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]; have := F₀.hseqq_lt31; split_ifs <;> omega
              have hsp : (SymTerm.app2 (.setp .ge { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 })
                    (.app2 (.ibin .add { basic := .s, width := .w32 }) rowT (.app2 (.shl { basic := .b, width := .w32 }) mbT (.const 7))) (.const 8))
                  (.var (.param 1608 .w32))).eval envK = some 1 := by
                change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK (.var (.param 1608 .w32))).bind (Fn2.eval (.setp .ge { basic := .s, width := .w32 }) a)) = _
                rw [hadd8, show SymTerm.eval envK (.var (.param 1608 .w32)) = some (paramInt L 1608 .w32) from hK_p hp1608]
                have hrow8_lt31 : (lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 + 8 < 2 ^ 31 := by
                  have := F₀.hseqq_lt31; omega
                simp [Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]
                have := F₀.hseqq_lt31; have := F₀.hseqq_nn; push_cast at hge; split_ifs <;> omega
              change ((SymTerm.eval envK tidCond).bind fun a => (SymTerm.eval envK _).bind (Fn2.eval (.pbin .or) a)).bind (Fn1.evalIn envK .pnot) = some 0
              rw [hvtc, hsp]; simp [Fn2.eval, Fn1.evalIn, Fn1.eval]
          refine ⟨by decide, _, haddr_ev, fun j hj => ?_⟩
          have hj0 : j = 0 := Nat.lt_one_iff.mp hj
          subst hj0; simp only [Nat.zero_mul, Nat.add_zero]
          refine Or.inr ⟨rfl, fun sz' s' i' hpre' => ?_⟩
          have F' := extract_pre_facts hC hT hdescs hpre'
          have hvm' := hpre_all sz' s' i' hpre'
          set bNat := (tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32).toNat
          set hNat := (tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32).toNat
          set qNat := ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 + (rAdd : ℤ)).toNat
          have hb' : bNat < sz'.B := by have := F'.hB_eq; omega
          have hh' : hNat < sz'.Hk * sz'.G := by have := F'.hH_eq; omega
          have hq' : qNat < sz'.seqlen_q ⟨bNat, hb'⟩ := by have := F'.hseqq_eq ⟨bNat, hb'⟩; omega
          have hoc := outputCell_LSE (M₀ := M₀) F' hb' hh' hq'
          have hmem := outputCell_inMem hvm' hoc
          have hw4 : Width.w32.bytes = 4 := rfl; rw [hw4] at hmem
          have haddr_eq : paramInt L 1792 .w64 +
              ((tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32) * signedBits .w64 (paramInt L 1848 .w64) +
               (tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32) * signedBits .w64 (paramInt L 1840 .w64) +
               ((lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 + (rAdd : ℤ))) * 4 =
              paramInt L 1792 .w64 +
              ((qNat : ℤ) + (hNat : ℤ) * signedBits .w64 (paramInt L 1840 .w64) +
               (bNat : ℤ) * signedBits .w64 (paramInt L 1848 .w64)) * 4 := by
            have hbZ : (bNat : ℤ) = tileIdx / paramInt L 2280 .w32 / paramInt L 2292 .w32 := Int.toNat_of_nonneg hdec.2.2.2.2.1
            have hhZ : (hNat : ℤ) = tileIdx / paramInt L 2280 .w32 % paramInt L 2292 .w32 := Int.toNat_of_nonneg hdec.2.2.1
            have hqZ : (qNat : ℤ) = (lseRowInTile tidVal : ℤ) + (tileIdx % paramInt L 2280 .w32) * 128 + (rAdd : ℤ) :=
              Int.toNat_of_nonneg (by omega)
            rw [hbZ, hhZ, hqZ]; ring
          rw [haddr_eq, Int.emod_eq_of_lt hmem.1 (by omega), Int.toNat_of_nonneg hmem.1]
          exact hoc
        split at hop
        · next tidCond rowPc mb =>
          simp only [Bool.and_eq_true] at hop
          obtain ⟨⟨⟨htc, hrp⟩, hmb⟩, hlse⟩ := hop
          have hbase_ev := hev_lseBase addr hlse
          exact hfinish_lse 0 rowPc mb tidCond (Or.inl rfl) htc hrp hmb (by simp)
            (by rw [hbase_ev]; simp only [Nat.cast_zero, add_zero])
        · next tidCond rowPc mb =>
          split at hop
          · next base =>
            simp only [Bool.and_eq_true] at hop
            obtain ⟨⟨⟨htc, hrp⟩, hmb⟩, hlse⟩ := hop
            have hbase_ev := hev_lseBase base hlse
            refine hfinish_lse 8 rowPc mb tidCond (Or.inr rfl) htc hrp hmb (by simp) ?_
            change (SymTerm.eval envK base).bind (fun a => (SymTerm.eval envK (.const 32)).bind
              (Fn2.eval (.ibin .add { basic := .b, width := .w64 }) a)) = _
            rw [hbase_ev]
            simp only [SymTerm.eval, Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
            rw [show ((8 : Nat) : ℤ) = 8 by decide, emod_lse_add32]
          · cases hop
        · cases hop
      · cases hop
    · -- Loop 285 continuation (`cond ≠ some 0` ⇒ `Inv285 (k + 1)` and `bodyRegs r8920` matches `k + 1`)
      intro _ hcond_ne
      have hdist : ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) = (k : ℤ) * (L.nctaid.x : ℤ) + (L.nctaid.x : ℤ) := by
        push_cast; ring
      have htc := hev_tile tCond htCond
      have hnext_lt : (cid.x : ℤ) + ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) < paramInt L 2276 .w32 := by
        by_contra hge
        apply hcond_ne
        have hadd : (SymTerm.app2 (.ibin .add { basic := .s, width := .w32 }) tCond (.var (.sreg .nctaidX))).eval envK =
            some ((tileIdx + (L.nctaid.x : ℤ)) % 2 ^ 32) := by
          change (SymTerm.eval envK tCond).bind (fun a => (SymTerm.eval envK (.var (.sreg .nctaidX))).bind
            (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
          rw [htc, show SymTerm.eval envK (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) from hK_sr hnx_env]
          simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
          split_ifs <;> omega
        change (SymTerm.eval envK _).bind (fun a => (SymTerm.eval envK (.var (.param 2276 .w32))).bind
          (Fn2.eval (.setp .lt { basic := .s, width := .w32 }) a)) = some 0
        rw [hadd, show SymTerm.eval envK (.var (.param 2276 .w32)) = some (paramInt L 2276 .w32) from hK_p hp2276]
        simp [Fn2.eval, Cmp.eval, ITy.read, toSigned, Width.bits]
        have := F₀.htotal_sm; have := F₀.htotal_r
        rw [hdist] at hge
        have htile_def : tileIdx = (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) := rfl
        split_ifs <;> omega
      refine ⟨hnext_lt, fun τ idx tI hlk z hz => ?_⟩
      dsimp only [List.lookup] at hlk
      by_cases hkey : ((tyCode τ, idx) == (3, 8920)) = true
      · rw [hkey] at hlk; dsimp only at hlk
        simp only [beq_iff_eq] at hkey
        injection hlk with htI; subst htI
        have hτ : τ = .bits .w32 ∧ idx = 8920 := by
          cases τ with
          | pred => simp [tyCode] at hkey
          | bits w => cases w <;> simp [tyCode] at hkey; exact ⟨rfl, hkey⟩
        obtain ⟨rfl, rfl⟩ := hτ
        have hnext_ev : tInv.eval (updEnv env (.iter 2) (some ((k + 1 : Nat) : ℤ))) =
            some ((cid.x : ℤ) + ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ)) := by
          unfold isTileTerm at htInv; split at htInv
          · have hknx1 : 0 ≤ ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) := by positivity
            have hk1_31 : ((k + 1 : Nat) : ℤ) < 2 ^ 31 := by have := F₀.hgx_pos; have := F₀.htotal_r; nlinarith
            have hkl1_31 : ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) < 2 ^ 31 := by have := F₀.htotal_r; omega
            simp only [SymTerm.eval, updEnv, hcx_env, hnx_env, Option.bind_eq_bind, Option.bind_some, Fn2.eval, IBin.eval,
              ITy.read, Width.bits, Option.map_some, Option.some.injEq, reduceCtorEq, ↓reduceIte]
            rw [toSigned_w32_of_bounds (show 0 ≤ (cid.x : ℤ) by omega) (by omega),
                toSigned_w32_of_bounds (show 0 ≤ ((k + 1 : Nat) : ℤ) by omega) hk1_31,
                toSigned_w32_of_bounds (show 0 ≤ (L.nctaid.x : ℤ) by omega) (by omega),
                Int.emod_eq_of_lt hknx1 (by omega),
                toSigned_w32_of_bounds hknx1 hkl1_31,
                Int.emod_eq_of_lt (by omega) (by have := F₀.htotal_r; omega)]
          · cases htInv
        rw [hnext_ev, Option.some.injEq] at hz; subst hz
        split at hbod8920
        · next t heq_br =>
          rw [heq_br]
          have ht_cur := hev_tile t hbod8920
          change (SymTerm.eval envK t).bind (fun a => (SymTerm.eval envK (.var (.sreg .nctaidX))).bind
            (Fn2.eval (.ibin .add { basic := .s, width := .w32 }) a)) = _
          rw [ht_cur, show SymTerm.eval envK (.var (.sreg .nctaidX)) = some (L.nctaid.x : ℤ) from hK_sr hnx_env]
          simp only [Option.bind_some, Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, Option.some.injEq, ↓reduceIte]
          have := F₀.htotal_r
          have htile_def : tileIdx = (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) := rfl
          rw [toSigned_w32_of_bounds htile_nn htile_lt31,
              toSigned_w32_of_bounds (by omega) (by omega),
              htile_def, show (cid.x : ℤ) + (k : ℤ) * (L.nctaid.x : ℤ) + (L.nctaid.x : ℤ) =
                (cid.x : ℤ) + ((k + 1 : Nat) : ℤ) * (L.nctaid.x : ℤ) by rw [hdist]; ring,
              Int.emod_eq_of_lt (by omega) (by omega)]
        · cases hbod8920
      · have hkf : ((tyCode τ, idx) == (3, 8920)) = false := by
          cases hb : ((tyCode τ, idx) == (3, 8920)) <;> simp_all
        rw [hkf] at hlk; cases hlk

set_option maxHeartbeats 1600000 in
/-- **Main Concrete Theorem** for FA-3 `FlashAttnFwdSm90` (`8a3789d9a6`):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, `TmaMapsFit L`, `∀ a m, L.tmaps a = some m → m.base % 16 = 0`,
`DescsLaid params binding tensorDescs L`, `L.cluster = ⟨1, 1, 1⟩`, any initial global memory `M₀` with `M₀.CellsLe8`
and no `.pair` cell strictly straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable state `g` from
`SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 384)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      ViewsInMemory ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  have hchk := checkOut_eq
  unfold checkOut at hchk
  cases hfp : fpExecStmtExt adList loopHints [] [] shflSites FpTree.empty [] 0 body with
  | none => simp [hfp] at hchk
  | some out =>
    rw [hfp] at hchk
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨hexOut, hopsNil⟩, hroNil⟩, hshfls_chk⟩, hloops_chk⟩ := hchk
    cases hl : out.loops with
    | nil => simp [hl] at hloops_chk
    | cons vc0 rest0 =>
      cases rest0 with
      | nil => simp [hl] at hloops_chk
      | cons vc1 rest1 =>
        cases rest1 with
        | cons _ _ => simp [hl] at hloops_chk
        | nil =>
          rw [hl] at hloops_chk
          simp only [Bool.and_eq_true] at hloops_chk
          obtain ⟨hvc0_chk, hvc1_chk⟩ := hloops_chk
          obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
          have F₀ := extract_pre_facts hC hT hdescs hpre₀
          have hntid_eq : L.ntid = some ⟨384, 1, 1⟩ := hC.1
          have hcta_bounds : ∀ c : Fin m,
              (L.cta c.val).ctaid.x < L.nctaid.x ∧
              (L.cta c.val).ctaid.y < L.nctaid.y ∧
              (L.cta c.val).ctaid.z < L.nctaid.z := by
            intro c
            have hcm : c.val < L.nctaid.x * L.nctaid.y * L.nctaid.z := lt_of_lt_of_le c.isLt hm
            have hxy_pos : 0 < L.nctaid.x * L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcm
            have hxpos : 0 < L.nctaid.x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
            have hypos : 0 < L.nctaid.y := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hxy_pos
            have hctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
              unfold Launch.cta; simp [hcluster, Dim3.size]
            rw [hctaid]; dsimp only [Dim3.pos]
            refine ⟨Nat.mod_lt _ hxpos, Nat.mod_lt _ hypos, ?_⟩
            exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hxpos hypos)).mpr (by simpa [Nat.mul_comm] using hcm)
          let shflPred : Fin m → Nat → Nat → Val 𝕜 → Prop := fun _ wid phase v =>
            v.bits? .w32 = some (if phase = 1 then ((wid / 4 : Nat) : ℤ) else (wid : ℤ)) ∧ v.Fits .w32
          have hmain :=
            sgrid_footprint_of_fpExecExt_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body)
              (regs := regs) (M₀ := M₀)
              (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
              (hints := loopHints) (assumes := []) (roHints := []) (shflSites := shflSites)
              (sp := shflPred)
              hfp
              (by rw [hexOut]; intro h; cases h)
              (fun c tid => by
                set cid := (L.cta c.val).ctaid
                obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
                change cid.x < L.nctaid.x at hcx_lt
                change cid.y < L.nctaid.y at hcy_lt
                change cid.z < L.nctaid.z at hcz_lt
                have htid_lt : tid.val < 384 := hn ▸ tid.isLt
                have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_ntid : (L.cta c.val).ntid = some ⟨384, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size, hntid_eq]
                have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_nctaid : (L.cta c.val).nctaid = L.nctaid := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hgx_lt31 : L.nctaid.x < 2 ^ 31 := hC.2.1
                have hcx_lt31 : cid.x < 2 ^ 31 := by omega
                let env : Var → Option ℤ := fun v =>
                  match v with
                  | .sreg .tidX => some (tid.val : ℤ)
                  | .sreg .ctaidX => some (cid.x : ℤ)
                  | .sreg .nctaidX => some (L.nctaid.x : ℤ)
                  | .param off w =>
                    match MemRead.load L.param off w with
                    | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
                    | _ => none
                  | _ => none
                have hok : FpEnvOk (L.cta c.val) tid.val env := {
                  noInit := fun _ _ => rfl
                  sreg32 := fun sr _ v hv z hz => by
                    cases sr <;> simp [env] at hz
                    · subst hz
                      simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster, Dim3.size] at hv
                      rw [Nat.mod_eq_of_lt htid_lt] at hv; subst hv; exact ⟨rfl, by omega⟩
                    · subst hz
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; exact ⟨rfl, by dsimp only [cid] at hcx_lt31; omega⟩
                    · subst hz
                      simp [Launch.sreg, hcta_nctaid] at hv
                      subst hv; exact ⟨rfl, by omega⟩
                  sreg64 := fun sr hw _ _ _ hz => by cases sr <;> simp [env, SReg.width] at hw hz
                  param := fun off w v hv z hz => by
                    rw [hcta_param] at hv
                    have hv' : MemRead.load L.param off w = some v := hv
                    simp only [env] at hz; rw [hv'] at hz
                    cases v with
                    | int z' =>
                      simp only at hz; split_ifs at hz with hfit
                      injection hz with hz; subst hz
                      exact ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2], by simp [Val.Fits, hfit.1, hfit.2]⟩
                    | num _ _ | pair _ _ => cases hz
                }
                have hparam_env : ∀ {off w z}, MemRead.load L.param off w = some (.int z) →
                    0 ≤ z → z < 2 ^ w.bits → env (.param off w) = some z := by
                  intro off w z hl h0 hlt; dsimp only [env]; rw [hl]; simp [h0, hlt]
                have hp1608 : env (.param 1608 .w32) = some (paramInt L 1608 .w32) :=
                  hparam_env F₀.hload_1608 F₀.hseqq_nn (by have := F₀.hseqq_lt31; simp [Width.bits]; omega)
                have hp1792 : env (.param 1792 .w64) = some (paramInt L 1792 .w64) :=
                  hparam_env F₀.hload_1792 F₀.hp1792_rng.1 F₀.hp1792_rng.2
                have hp1840 : env (.param 1840 .w64) = some (paramInt L 1840 .w64) :=
                  hparam_env F₀.hload_1840 F₀.hp1840_rng.1 F₀.hp1840_rng.2
                have hp1848 : env (.param 1848 .w64) = some (paramInt L 1848 .w64) :=
                  hparam_env F₀.hload_1848 F₀.hp1848_rng.1 F₀.hp1848_rng.2
                have hp2276 : env (.param 2276 .w32) = some (paramInt L 2276 .w32) :=
                  hparam_env F₀.hload_2276 F₀.htotal_r.1 (by have := F₀.htotal_r.2; simp [Width.bits]; omega)
                have hp2280 : env (.param 2280 .w32) = some (paramInt L 2280 .w32) :=
                  hparam_env F₀.hload_2280 F₀.hm_block_r.1 (by have := F₀.hm_block_r.2; simp [Width.bits]; omega)
                have hp2284 : env (.param 2284 .w32) = some (paramInt L 2284 .w32) :=
                  hparam_env F₀.hload_2284 F₀.hp2284_r.1 F₀.hp2284_r.2
                have hp2288 : env (.param 2288 .w32) = some (paramInt L 2288 .w32) :=
                  hparam_env F₀.hload_2288 F₀.hp2288_r.1 F₀.hp2288_r.2
                have hp2292 : env (.param 2292 .w32) = some (paramInt L 2292 .w32) :=
                  hparam_env F₀.hload_2292 F₀.hhead_r.1 (by have := F₀.hhead_r.2; simp [Width.bits]; omega)
                have hp2296 : env (.param 2296 .w32) = some (paramInt L 2296 .w32) :=
                  hparam_env F₀.hload_2296 F₀.hp2296_r.1 F₀.hp2296_r.2
                have hp2300 : env (.param 2300 .w32) = some (paramInt L 2300 .w32) :=
                  hparam_env F₀.hload_2300 F₀.hp2300_r.1 F₀.hp2300_r.2
                refine ⟨env, hok, (fun _ h => nomatch h),
                  (by rw [hopsNil]; intro _ h; cases h),
                  (by rw [hroNil]; intro _ h; cases h),
                  ?_, ?_⟩
                · -- All 15 warp-uniform `shfl.sync.idx` VCs
                  intro sh hsh_mem
                  have hsh := hshfls_chk sh hsh_mem
                  unfold checkShfl at hsh
                  by_cases hp1 : sh.phase = 1
                  · simp only [hp1, beq_self_eq_true, ↓reduceIte] at hsh
                    split at hsh
                    · next heq_src =>
                      refine SymShflVC.valid_of_eval_eq (z := ((tid.val / 32 / 4 : Nat) : ℤ)) ?_ (fun v => by simp [shflPred, hp1])
                      intro _
                      rw [heq_src]
                      simp [SymTerm.eval, env, Fn2.eval, ITy.read, Width.bits]
                      omega
                    · cases hsh
                  · have hp1f : (sh.phase == 1) = false := by simp [hp1]
                    simp only [hp1f, Bool.false_eq_true, ↓reduceIte] at hsh
                    split at hsh
                    · next heq_src =>
                      refine SymShflVC.valid_of_eval_eq (z := ((tid.val / 32 : Nat) : ℤ)) ?_ (fun v => by simp [shflPred, hp1])
                      intro _
                      rw [heq_src]
                      simp [SymTerm.eval, env, Fn2.eval, ITy.read, Width.bits]
                      omega
                    · cases hsh
                · -- Both loops: `vc0` (producer TMA loads `2988`/`3145`) and `vc1` (consumer persistent loop `285`)
                  rw [hl]
                  intro vc' hvc_mem
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc_mem
                  rcases hvc_mem with rfl | rfl
                  · -- Loop 2988 + Subloop 3145: pure TMA loads (`AR := True`)
                    obtain ⟨epc1, er1, br1, c1, ops1, epc2, er2, br2, c2, sops2, rfl, hops1, hsops2⟩ := checkL2988_elim hvc0_chk
                    unfold SymLoopVCExt.Valid; intro _
                    refine ⟨fun _ => True, trivial, (fun _ _ _ h => nomatch h), fun k _ => ?_⟩
                    refine ⟨updEnv env (.iter 0) (some (k : ℤ)), fun v hv => by simp [updEnv, hv 0 List.mem_cons_self], by simp [updEnv],
                      ?_, (fun _ h => nomatch h), ?_, fun _ _ => ⟨trivial, fun _ _ _ h => nomatch h⟩⟩
                    · intro op hop
                      have hld := hops1 op hop
                      unfold checkLoadOnly at hld; split at hld
                      · next s pc off cs g4 =>
                        intro _; refine ⟨off, rfl, fun _ _ _ _ _ _ => ?_⟩
                        split_ifs <;> intro _ _ _ _ <;> trivial
                      · cases hld
                    · intro sl hsl; simp only [List.mem_singleton] at hsl; subst hsl
                      unfold SymLoopVCExt.Valid; intro _
                      refine ⟨fun _ => True, trivial, (fun _ _ _ h => nomatch h), fun k1 _ => ?_⟩
                      refine ⟨updEnv (updEnv env (.iter 0) (some (k : ℤ))) (.iter 1) (some (k1 : ℤ)),
                        fun v hv => by simp [updEnv, hv 1 List.mem_cons_self], by simp [updEnv],
                        ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), fun _ _ => ⟨trivial, fun _ _ _ h => nomatch h⟩⟩
                      intro op hop
                      have hld := hsops2 op hop
                      unfold checkLoadOnly at hld; split at hld
                      · next s pc off cs g4 =>
                        intro _; refine ⟨off, rfl, fun _ _ _ _ _ _ => ?_⟩
                        split_ifs <;> intro _ _ _ _ <;> trivial
                      · cases hld
                  · exact valid_l285 F₀ hC hT hBase16 hdescs hpre_all hcta_tmaps
                      htid_lt hcx_lt hgx_lt31 hcx_lt31 rfl rfl rfl
                      hp1608 hp1792 hp1840 hp1848 hp2276 hp2280 hp2284 hp2288 hp2292 hp2296 hp2300 hvc1_chk)
              hm8
              hsteps
          refine ⟨?_, hmain.2.2⟩
          intro a ha
          have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w haw
            rcases haw with ⟨rfl, hO⟩ | ⟨rfl, hLSE⟩
            · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w16 (Or.inl (hO sz₀ s₀ i₀ hpre₀))
              have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hdisj ⊢
              rcases hdisj with h1 | h2
              · right; exact_mod_cast h1
              · left; exact_mod_cast h2
            · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inl (hLSE sz₀ s₀ i₀ hpre₀))
              have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hdisj ⊢
              rcases hdisj with h1 | h2
              · right; exact_mod_cast h1
              · left; exact_mod_cast h2
          exact hmain.2.1 a hfar (hnp a)

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_3.FlashAttnFwdSm90.«8a3789d9a6».Concrete
