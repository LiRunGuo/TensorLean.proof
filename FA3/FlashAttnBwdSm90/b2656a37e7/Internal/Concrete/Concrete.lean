import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnBwdSm90` (`b2656a37e7`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX of
`FlashAttnBwdSm90` (`hdim=128, bf16, GQA=1, Is_causal=1, LPT=1, Deterministic=0,
TileShape_MNK=(64,128,128), SingleTileBwdLPTScheduler`) directly via
`sgrid_footprint_of_fpExecExt_noPairStraddle` to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

covering all 20 producer TMA loads (12 top-level + 8 inside loop `1720`), all 6 `bulkReduce`
writes to `dQaccum` (2 pre-loop odd-tile writes at `2013`/`2027` + 4 inside loop `2050`),
and both epilogue `bulkReduce` writes to `dVaccum` (`1529`) and `dKaccum` (`1556`).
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
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open PtxSem.Symbolic.Reconstruct.StructuralTactic
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb0ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb0EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb0EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.b2656a37e7.Concrete

/-! ## 1. Compiled PTX, Loop Hints, and Structural Certificate Matchers -/

private def ptx : String :=
  include_str "../../kernel.ptx"

private def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb0ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_24CollectiveEpilogueBwdGQAISC_fSF_Li256ELb0ELb0EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb0EEEEEEEEEvNT_6ParamsE"

private def tInv6029 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 16384)
private def tInv6030 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 101)) tInv6029
private def tInv6031 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.iter 100)) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 2))

private def loopHints : List FpLoopHintExt := [
  { site := 1720, iterVar := 0, invModified := [] },
  { site := 2050, iterVar := 1, invModified := [
      ((3, 6029), tInv6029),
      ((3, 6030), tInv6030),
      ((3, 6031), tInv6031)
    ] }
]

private def isFastDiv (pDiv pMul pSh : Nat) (isNum : SymTerm → Bool) : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .eq ⟨.s, .w32⟩) (.var (.param pd .w32)) (.const 1))
      n1
      (.app2 (.shr ⟨.u, .w32⟩)
        (.app2 (.ibin .mulHi ⟨.u, .w32⟩) n2 (.var (.param pm .w32)))
        (.var (.param ps .w32))) =>
    Nat.beq pd pDiv && Nat.beq pm pMul && Nat.beq ps pSh && isNum n1 && isNum n2
  | _ => false

private def isCtaidX : SymTerm → Bool
  | .var (.sreg .ctaidX) => true
  | _ => false

private def isGrpIdx : SymTerm → Bool := isFastDiv 1304 1308 1312 isCtaidX

private def isGrpRem : SymTerm → Bool
  | .app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.sreg .ctaidX))
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 1304 .w32)) g) => isGrpIdx g
  | _ => false

private def isFullGrpPred : SymTerm → Bool
  | .app2 (.setp .lt ⟨.s, .w32⟩) g (.var (.param 1328 .w32)) => isGrpIdx g
  | _ => false

private def isQFull : SymTerm → Bool := isFastDiv 1292 1296 1300 isGrpRem
private def isQRem  : SymTerm → Bool := isFastDiv 1316 1320 1324 isGrpRem

private def isNBlock : SymTerm → Bool
  | .app3 .selp p qf qr => isFullGrpPred p && isQFull qf && isQRem qr
  | _ => false

private def isBhInGrp : SymTerm → Bool
  | .app2 (.ibin .sub ⟨.s, .w32⟩) rem
      (.app3 .selp p
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 1292 .w32)) qf)
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 1316 .w32)) qr)) =>
    isGrpRem rem && isFullGrpPred p && isQFull qf && isQRem qr
  | _ => false

private def isBh : SymTerm → Bool
  | .app3 (.madLo ⟨.s, .w32⟩) (.var (.param 1292 .w32)) g bhg =>
    isGrpIdx g && isBhInGrp bhg
  | _ => false

private def isBidB : SymTerm → Bool := isFastDiv 1280 1284 1288 isBh

private def isBidH : SymTerm → Bool
  | .app2 (.ibin .sub ⟨.s, .w32⟩) bh
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 1280 .w32)) bb) =>
    isBh bh && isBidB bb
  | _ => false

private def isHeadK : SymTerm → Bool := isFastDiv 1168 1172 1176 isBidH

private def isDiv64 (isArg : SymTerm → Bool) : SymTerm → Bool
  | .app2 (.shr ⟨.s, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) a1
        (.app2 (.shr ⟨.u, .w32⟩)
          (.app2 (.shr ⟨.s, .w32⟩) a2 (.const 31))
          (.const 26)))
      (.const 6) => isArg a1 && isArg a2
  | _ => false

private def isNmArg : SymTerm → Bool
  | .app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 63) => true
  | _ => false

private def isNmTerm : SymTerm → Bool := isDiv64 isNmArg

private def isMMinArg : SymTerm → Bool
  | .app2 (.ibin .sub ⟨.s, .w32⟩)
      (.app2 (.ibin .sub ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 0 .w32))
          (.app2 (.shl ⟨.b, .w32⟩) nb (.const 7)))
        (.var (.param 16 .w32)))
      (.var (.param 972 .w32)) => isNBlock nb
  | _ => false

private def isMMin : SymTerm → Bool
  | .app2 (.ibin .max ⟨.s, .w32⟩) d (.const 0) => isDiv64 isMMinArg d
  | _ => false

private def isMStart : SymTerm → Bool
  | .app3 .selp
      (.app1 .pnot (.app2 (.pbin .xor)
        (.app2 (.setp .eq ⟨.b, .w32⟩)
          (.app2 (.ibin .and ⟨.b, .w32⟩)
            (.app2 (.ibin .sub ⟨.s, .w32⟩) nm mm1)
            (.const 1))
          (.const 1))
        (.const 0)))
      mm2
      (.app2 (.ibin .add ⟨.s, .w32⟩) mm3 (.const 1)) =>
    isNmTerm nm && isMMin mm1 && isMMin mm2 && isMMin mm3
  | _ => false

private def isMStartLin : SymTerm → Bool
  | .app2 (.shl ⟨.b, .w32⟩) ms (.const 13) => isMStart ms
  | _ => false

private def isHbBH : SymTerm → Bool
  | .app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) bb))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) bh)) =>
    isBidB bb && isBidH bh
  | _ => false

private def isHbHB : SymTerm → Bool
  | .app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) bh))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) bb)) =>
    isBidH bh && isBidB bb
  | _ => false

private def isMMinLin : SymTerm → Bool
  | .app2 (.shl ⟨.b, .w32⟩) mm (.const 13) => isMMin mm
  | _ => false

private def isPreDqAddr : SymTerm → Bool
  | .app2 (.ibin .add ⟨.s, .w64⟩)
      (.var (.param 64 .w64))
      (.app2 (.shl ⟨.b, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) hb (.app1 (.cvt true .w32 true .w64 .w64) idx))
        (.const 2)) =>
    isHbBH hb && (isMMinLin idx || match idx with
      | .app2 (.ibin .add ⟨.s, .w32⟩) ml (.const 4096) => isMMinLin ml
      | _ => false)
  | _ => false

private def isDkvAccumAddr (pBase pHead pBatch : Nat) : SymTerm → Bool
  | .app2 (.ibin .add ⟨.s, .w64⟩)
      (.var (.param pb .w64))
      (.app2 (.shl ⟨.b, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩)
          (.app2 (.ibin .add ⟨.s, .w64⟩)
            (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param ph .w64)) (.app1 (.cvt true .w32 true .w64 .w64) hk))
            (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.shl ⟨.b, .w32⟩) nb (.const 14))))
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param pbs .w64)) (.app1 (.cvt true .w32 true .w64 .w64) bb)))
        (.const 2)) =>
    Nat.beq pb pBase && Nat.beq ph pHead && Nat.beq pbs pBatch && isHeadK hk && isNBlock nb && isBidB bb
  | _ => false

private def isNotNmLeMMin : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .le ⟨.s, .w32⟩) nm mm) => isNmTerm nm && isMMin mm
  | _ => false

private def isNotNmEqMMin1 : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) nm (.app2 (.ibin .add ⟨.s, .w32⟩) mm (.const 1))) =>
    isNmTerm nm && isMMin mm
  | _ => false

private def isLoopDqAddr : SymTerm → Bool
  | .app2 (.ibin .add ⟨.s, .w64⟩)
      (.var (.param 64 .w64))
      (.app2 (.shl ⟨.b, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) hb (.app1 (.cvt true .w32 true .w64 .w64) lin))
        (.const 2)) =>
    isHbBH hb && symTermEq lin tInv6030
  | .app2 (.ibin .add ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 64 .w64)) (.app2 (.shl ⟨.b, .w64⟩) hb (.const 2)))
        (.const c))
      (.app2 (.mulWide ⟨.s, .w32⟩)
        (.app2 (.ibin .add ⟨.s, .w32⟩) msl off)
        (.const 4)) =>
    isHbHB hb && (c == 16384 || c == 32768 || c == 49152) && isMStartLin msl && symTermEq off tInv6029
  | _ => false

private def checkLoadOnly : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkTopOp : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | .memStore _ _ addr .w32 16384 =>
    isDkvAccumAddr 1088 1112 1120 addr || isDkvAccumAddr 1128 1152 1160 addr
  | .memStore _ (_ :: _ :: pc2 :: _) addr .w32 4096 =>
    isNotNmLeMMin pc2 && isPreDqAddr addr
  | _ => false

private def checkL2050Op : SymTmaOp → Bool
  | .memStore _ _ addr .w32 4096 => isLoopDqAddr addr
  | _ => false

private def checkL1720 : SymLoopVCExt → Bool
  | .mk 1720 0 [] _ _ [] _ _ false ops [] [] => ops.all checkLoadOnly
  | _ => false

private def checkL2050 : SymLoopVCExt → Bool
  | .mk 2050 1 [] (epc0 :: epc1 :: _) er
      [((3, 6029), i0), ((3, 6030), i1), ((3, 6031), i2)]
      br
      (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) cM (.const 2)) cNm)
      false ops [] [] =>
    isNotNmEqMMin1 epc0 && isNotNmLeMMin epc1 &&
    symTermEq i0 tInv6029 && symTermEq i1 tInv6030 && symTermEq i2 tInv6031 &&
    symTermEq cM tInv6031 && isNmTerm cNm &&
    (match er.get (.bits .w32) 6029 with | .const 0 => true | _ => false) &&
    isMStartLin (er.get (.bits .w32) 6030) &&
    isMStart (er.get (.bits .w32) 6031) &&
    symTermEq (br.get (.bits .w32) 6029) (.app2 (.ibin .add ⟨.s, .w32⟩) tInv6029 (.const 16384)) &&
    symTermEq (br.get (.bits .w32) 6030) (.app2 (.ibin .add ⟨.s, .w32⟩) tInv6030 (.const 16384)) &&
    symTermEq (br.get (.bits .w32) 6031) (.app2 (.ibin .add ⟨.s, .w32⟩) tInv6031 (.const 2)) &&
    ops.all checkL2050Op
  | _ => false

private def checkFpOut (o : Option FpExecOutExt) : Bool :=
  match o with
  | some out =>
    out.exited && out.roLoads.isEmpty && out.shfls.isEmpty &&
    out.ops.all checkTopOp &&
    match out.loops with
    | [vc0, vc1] => checkL1720 vc0 && checkL2050 vc1
    | _ => false
  | none => false

private def checkOut : Bool :=
  checkFpOut (fpExecStmtExt (stmtAsyncDsts body).eraseDups loopHints [] [] [] FpTree.empty [] 0 body)

set_option maxHeartbeats 16000000 in
private theorem checkOut_eq : checkOut = true := by rfl

private theorem checkL1720_elim {vc : SymLoopVCExt} (h : checkL1720 vc = true) :
    ∃ epc er br c ops,
      vc = .mk 1720 0 [] epc er [] br c false ops [] [] ∧
      (∀ op ∈ ops, checkLoadOnly op = true) := by
  unfold checkL1720 at h; split at h
  · simp only [List.all_eq_true] at h
    exact ⟨_, _, _, _, _, rfl, h⟩
  · cases h

private theorem checkL2050_elim {vc : SymLoopVCExt} (h : checkL2050 vc = true) :
    ∃ epc0 epc1 epcTail er br cNm ops,
      vc = .mk 2050 1 [] (epc0 :: epc1 :: epcTail) er
             [((3, 6029), tInv6029), ((3, 6030), tInv6030), ((3, 6031), tInv6031)]
             br
             (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) tInv6031 (.const 2)) cNm)
             false ops [] [] ∧
      isNotNmEqMMin1 epc0 = true ∧ isNotNmLeMMin epc1 = true ∧ isNmTerm cNm = true ∧
      (match er.get (.bits .w32) 6029 with | .const 0 => true | _ => false) = true ∧
      isMStartLin (er.get (.bits .w32) 6030) = true ∧
      isMStart (er.get (.bits .w32) 6031) = true ∧
      br.get (.bits .w32) 6029 = .app2 (.ibin .add ⟨.s, .w32⟩) tInv6029 (.const 16384) ∧
      br.get (.bits .w32) 6030 = .app2 (.ibin .add ⟨.s, .w32⟩) tInv6030 (.const 16384) ∧
      br.get (.bits .w32) 6031 = .app2 (.ibin .add ⟨.s, .w32⟩) tInv6031 (.const 2) ∧
      (∀ op ∈ ops, checkL2050Op op = true) := by
  unfold checkL2050 at h; split at h
  · simp only [Bool.and_eq_true, List.all_eq_true, symTermEq_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hi0⟩, hi1⟩, hi2⟩, hcM⟩, hcNm⟩, he0⟩, he1⟩, he2⟩, hb0⟩, hb1⟩, hb2⟩, hops⟩
    subst hi0; subst hi1; subst hi2; subst hcM
    exact ⟨_, _, _, _, _, _, _, rfl, h0, h1, hcNm, he0, he1, he2, hb0, hb1, hb2, hops⟩
  · cases h

/-! ## 2. Pure Arithmetic, FastDivmod, and LPT Scheduler Lemmas -/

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
      have h2 : (1 : ℤ) ≤ 2 ^ (sn + 1) := one_le_pow₀ (by norm_num)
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

private theorem loweredEvalNz_ite_nz {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {c e1 e2 : Layout.Expr}
    (hc : LoweredEvalNz b ps L M c)
    (h : LoweredEvalNz b ps L M (c.ite e1 e2)) :
    LoweredEvalNz b ps L M e1 := by
  obtain ⟨vc, hvc, zc, hzc, hznz⟩ := hc
  obtain ⟨v, hv, z, hzv, hnz⟩ := h
  rw [Spec.Lowering.eval, hvc] at hv
  cases vc with
  | str _ => simp [SrcValue.toInt] at hzc
  | _ =>
    simp only [hzc, Option.bind_eq_bind, Option.bind_some, hznz, ne_eq, not_false_eq_true, ite_true] at hv
    exact ⟨v, hv, z, hzv, hnz⟩

private theorem loweredEvalNz_fastDivmod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s) (hd_lt31 : d < 2 ^ 31)
    (h : LoweredEvalNz b ps L M (Spec.Layout.Expr.fastDivmod (.var x))) :
    (1 < d → s ≤ 32) ∧
    ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d := by
  have hgt1 : 1 < d → s ≤ 32 ∧ d ≤ 2 ^ (s.toNat + 1) ∧ m = (2 ^ (32 + s.toNat) + d - 1) / d := by
    intro hd1
    have hvd : srcVar b ps L (x ++ ".divisor") = some (.int d) := hd
    have hvm : srcVar b ps L (x ++ ".multiplier") = some (.int m) := hm
    have hvs : srcVar b ps L (x ++ ".shift_right") = some (.int s) := hs
    have hle0 : eval b ps L M (.le (.var (x ++ ".divisor")) 1) = some (.int 0) := by
      have : ¬ (d ≤ 1) := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvd, this]
    obtain ⟨v, hv, z, hzv, hnz⟩ := h
    dsimp only [Spec.Layout.Expr.fastDivmod] at hv
    rw [Spec.Lowering.eval, hle0] at hv
    simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq,
      not_true_eq_false, ite_false] at hv
    obtain ⟨hbounds, hmeq⟩ := loweredEvalNz_and ⟨v, hv, z, hzv, hnz⟩
    obtain ⟨hgt_pow, hdle⟩ := loweredEvalNz_and hbounds
    have hpow_s : eval b ps L M (.pow 2 (.var (x ++ ".shift_right"))) = some (.int (2 ^ s.toNat)) := by
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.toInt, hvs, hs0]
    have hpow_s1 : eval b ps L M (.pow 2 (.add (.var (x ++ ".shift_right")) 1)) =
        some (.int (2 ^ (s.toNat + 1))) := by
      have hs1 : 0 ≤ s + 1 := by omega
      have hnat : (s + 1).toNat = s.toNat + 1 := by omega
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.toInt, hvs, hs1, hnat]
    have h2s_lt : (2 : ℤ) ^ s.toNat < d := loweredEvalNz_lt_int hgt_pow hpow_s hd
    have hd_le_pow : d ≤ 2 ^ (s.toNat + 1) := loweredEvalNz_le_int hdle hd hpow_s1
    have hs_le32 : s ≤ 32 := by
      by_contra hgt
      have h32 : 32 ≤ s.toNat := by omega
      have hpow_ge : (2 : ℤ) ^ 32 ≤ 2 ^ s.toNat := pow_le_pow_right₀ (by norm_num) h32
      omega
    have hm_rhs : eval b ps L M (.div (.sub (.add (.pow 2 (.add 32 (.var (x ++ ".shift_right"))))
        (.var (x ++ ".divisor"))) 1) (.var (x ++ ".divisor"))) =
        some (.int ((2 ^ (32 + s.toNat) + d - 1) / d)) := by
      have hs32 : 0 ≤ 32 + s := by omega
      have hnat : (32 + s).toNat = 32 + s.toNat := by omega
      have hdnz : d ≠ 0 := by omega
      have hnn : 0 ≤ (2 : ℤ) ^ (32 + s.toNat) + d - 1 := by
        have : (1 : ℤ) ≤ 2 ^ (32 + s.toNat) := one_le_pow₀ (by norm_num)
        omega
      have htdiv : (2 ^ (32 + s.toNat) + d - 1 : ℤ).tdiv d = (2 ^ (32 + s.toNat) + d - 1) / d :=
        Int.tdiv_eq_ediv_of_nonneg hnn
      simp [Spec.Lowering.eval, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
        Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.toInt,
        hvs, hvd, hs32, hnat, hdnz, htdiv]
    have hm_eq : m = (2 ^ (32 + s.toNat) + d - 1) / d := by
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hmeq
      rw [hm] at hva; rcases Option.some.inj hva with rfl
      rw [hm_rhs] at hvb; rcases Option.some.inj hvb with rfl
      simp only [Spec.Lowering.SrcValue.toInt, Option.some.injEq] at hza hzb
      omega
    exact ⟨hs_le32, hd_le_pow, hm_eq⟩
  refine ⟨fun hd1 => (hgt1 hd1).1, ?_⟩
  intro n hn0 hn1 hd_pos
  by_cases hd1 : d = 1
  · simp [hd1]
  · simp only [hd1, ite_false]
    obtain ⟨_, hd_le, hm_eq⟩ := hgt1 (by omega)
    exact fastDivmod_quotient_pure (by omega) hs0 hd_le hm_eq hn0 hn1

private theorem loweredHolds_fastDivmod {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
    [Spec.Transcendental 𝕜] {b : Binding} {ps : List Param} {L : Launch 𝕜} {M : Mem 𝕜}
    {x : String} {d m s : ℤ} {rv : ExtReal 𝕜}
    (hd : eval b ps L M (.var (x ++ ".divisor")) = some (.int d))
    (hm : eval b ps L M (.var (x ++ ".multiplier")) = some (.int m))
    (hs : eval b ps L M (.var (x ++ ".shift_right")) = some (.int s))
    (hs0 : 0 ≤ s) (hd_lt31 : d < 2 ^ 31)
    (h : eval b ps L M (Spec.Layout.Expr.fastDivmod (.var x)) = some (.int 1) ∨
      ∃ r : ExtReal 𝕜, eval b ps L M (Spec.Layout.Expr.fastDivmod (.var x)) = some (.real r) ∧ r = rv) :
    (1 < d → s ≤ 32) ∧
    ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < d →
      (if d = 1 then n else (n * m / 2 ^ 32) / 2 ^ s.toNat) = n / d := by
  have hnz : LoweredEvalNz b ps L M (Spec.Layout.Expr.fastDivmod (.var x)) := by
    rcases h with h1 | ⟨r, hr, _⟩
    · exact ⟨.int 1, h1, 1, rfl, by decide⟩
    · exfalso
      have hvd : srcVar b ps L (x ++ ".divisor") = some (.int d) := hd
      have eval_and_ne_real : ∀ (e1 e2 : Spec.Layout.Expr) (r0 : ExtReal 𝕜),
          eval b ps L M (.and e1 e2) ≠ some (.real r0) := by
        intro e1 e2 r0 h0
        simp only [Spec.Lowering.eval, Option.bind_eq_bind] at h0
        cases h1 : eval b ps L M e1 <;> rw [h1] at h0
        · cases h0
        · rename_i v1; cases hv1 : v1.toInt <;> simp [hv1] at h0
          split_ifs at h0
          · cases h0
          · cases h2 : eval b ps L M e2 <;> rw [h2] at h0
            · cases h0
            · rename_i v2; cases hv2 : v2.toInt <;> simp [hv2] at h0
      dsimp only [Spec.Layout.Expr.fastDivmod] at hr
      by_cases hle : d ≤ 1
      · have hle1 : eval b ps L M (.le (.var (x ++ ".divisor")) 1) = some (.int 1) := by
          simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
            Spec.Lowering.SrcValue.toInt, hvd, hle]
        rw [Spec.Lowering.eval, hle1] at hr
        simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq,
          one_ne_zero, not_false_eq_true, ite_true] at hr
        exact eval_and_ne_real _ _ _ hr
      · have hle0 : eval b ps L M (.le (.var (x ++ ".divisor")) 1) = some (.int 0) := by
          simp [Spec.Lowering.eval, Spec.Lowering.cmpOp, Spec.Lowering.intOp, Spec.Layout.Expr.ofNat_eq,
            Spec.Lowering.SrcValue.toInt, hvd, hle]
        rw [Spec.Lowering.eval, hle0] at hr
        simp only [Spec.Lowering.SrcValue.toInt, Option.bind_eq_bind, Option.bind_some, ne_eq,
          not_true_eq_false, ite_false] at hr
        exact eval_and_ne_real _ _ _ hr
  exact loweredEvalNz_fastDivmod hd hm hs hs0 hd_lt31 hnz

private theorem lpt_scheduler_bounds {B H NN L2m L2M q L2r x : ℤ}
    (hB : 0 < B) (hH : 0 < H) (hNN : 0 < NN) (hL2m : 1 ≤ L2m)
    (hL2M : L2M = L2m * NN) (hq : q = (H * B) / L2m)
    (hL2r : L2r = if (H * B) % L2m = 0 then 1 else (H * B) % L2m)
    (hx0 : 0 ≤ x) (hx_lt : x < NN * H * B) :
    let sec := x / L2M
    let rem := x % L2M
    let d := if sec < q then L2m else L2r
    let nb := rem / d
    let bh := sec * L2m + rem % d
    0 ≤ sec ∧ sec ≤ q ∧
    0 ≤ rem ∧ rem < L2M ∧
    1 ≤ d ∧ d ≤ L2m ∧
    0 ≤ nb ∧ nb < NN ∧
    0 ≤ bh ∧ bh < H * B ∧
    0 ≤ bh / H ∧ bh / H < B ∧
    0 ≤ bh % H ∧ bh % H < H := by
  intro sec rem d nb bh
  have hL2M_pos : 0 < L2M := by rw [hL2M]; nlinarith
  have hsec_nn : 0 ≤ sec := Int.ediv_nonneg hx0 (by omega)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg x (by omega)
  have hrem_lt : rem < L2M := Int.emod_lt_of_pos x hL2M_pos
  have hx_eq : x = L2M * sec + rem := (Int.mul_ediv_add_emod x L2M).symm
  have hHB_eq : H * B = L2m * q + (H * B) % L2m := by rw [hq]; exact (Int.mul_ediv_add_emod (H * B) L2m).symm
  have hHB_mod_nn : 0 ≤ (H * B) % L2m := Int.emod_nonneg _ (by omega)
  have hHB_mod_lt : (H * B) % L2m < L2m := Int.emod_lt_of_pos _ (by omega)
  have hNNHB : NN * H * B = L2M * q + NN * ((H * B) % L2m) := by
    have h1 : NN * (H * B) = NN * (L2m * q + (H * B) % L2m) := congrArg (NN * ·) hHB_eq
    rw [hL2M]; linarith
  have hsec_le : sec ≤ q := by
    by_contra hgt
    have h1 : q + 1 ≤ sec := by omega
    have h2 : L2M * (q + 1) ≤ L2M * sec := mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : NN * ((H * B) % L2m) < L2M := by rw [hL2M]; nlinarith
    linarith
  have hcase_not : ¬ sec < q → sec = q ∧ 0 < (H * B) % L2m ∧ d = (H * B) % L2m ∧ rem < NN * d := by
    intro hnot
    have hsq : sec = q := by omega
    have hrem_lt_r : rem < NN * ((H * B) % L2m) := by rw [hsq] at hx_eq; linarith
    have hmod_pos : 0 < (H * B) % L2m := by
      by_contra h0
      have h0' : (H * B) % L2m = 0 := by omega
      rw [h0', mul_zero] at hrem_lt_r; omega
    have hd_eq : d = (H * B) % L2m := by
      simp only [d, hnot, ite_false, hL2r, show ¬ ((H * B) % L2m = 0) by omega, ite_false]
    exact ⟨hsq, hmod_pos, hd_eq, by rw [hd_eq]; exact hrem_lt_r⟩
  have hd_bounds : 1 ≤ d ∧ d ≤ L2m := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; omega
    · obtain ⟨_, hmp, hdeq, _⟩ := hcase_not hlt
      rw [hdeq]; omega
  have hrem_lt_NNd : rem < NN * d := by
    by_cases hlt : sec < q
    · simp only [d, hlt, ite_true]; rw [hL2M] at hrem_lt; linarith
    · exact (hcase_not hlt).2.2.2
  have hnb_nn : 0 ≤ nb := Int.ediv_nonneg hrem_nn (by omega)
  have hnb_lt : nb < NN := by rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < d)]; linarith
  have hrm_nn : 0 ≤ rem % d := Int.emod_nonneg _ (by omega)
  have hrm_lt : rem % d < d := Int.emod_lt_of_pos _ (by omega)
  have hbh_nn : 0 ≤ bh := by have : 0 ≤ sec * L2m := mul_nonneg hsec_nn (by omega); omega
  have hbh_lt : bh < H * B := by
    by_cases hlt : sec < q
    · have h1 : sec * L2m + L2m ≤ q * L2m := by nlinarith
      have h2 : d = L2m := by simp [d, hlt]
      have h3 : rem % d < L2m := by linarith
      linarith
    · obtain ⟨hsq, _, hdeq, _⟩ := hcase_not hlt
      have h1 : sec * L2m = L2m * q := by rw [hsq]; ring
      have h3 : rem % d < (H * B) % L2m := by linarith
      linarith
  have hb_nn : 0 ≤ bh / H := Int.ediv_nonneg hbh_nn (by omega)
  have hb_lt : bh / H < B := by rw [Int.ediv_lt_iff_lt_mul hH]; linarith
  have hh_nn : 0 ≤ bh % H := Int.emod_nonneg _ (by omega)
  have hh_lt : bh % H < H := Int.emod_lt_of_pos _ hH
  exact ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_bounds.1, hd_bounds.2, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hb_nn, hb_lt, hh_nn, hh_lt⟩

private theorem mod64_signed64_stride_local (elemBytes p64 p88 p96 h b lin : ℤ) :
    (p64 + (h * signedBits .w64 p88 + b * signedBits .w64 p96 + lin) * elemBytes) % 2 ^ 64 =
    (p64 + (b * p96 + h * p88 + lin) * elemBytes) % 2 ^ 64 := by
  have h88 : signedBits .w64 p88 = p88 ∨ signedBits .w64 p88 = p88 - 2 ^ 64 := by
    unfold signedBits; split_ifs <;> [left; right] <;> simp [Width.bits]
  have h96 : signedBits .w64 p96 = p96 ∨ signedBits .w64 p96 = p96 - 2 ^ 64 := by
    unfold signedBits; split_ifs <;> [left; right] <;> simp [Width.bits]
  rcases h88 with h88 | h88 <;> rcases h96 with h96 | h96 <;> rw [h88, h96]
  · congr 1; ring
  · rw [show p64 + (h * p88 + b * (p96 - 2 ^ 64) + lin) * elemBytes =
        (p64 + (b * p96 + h * p88 + lin) * elemBytes) + (-b * elemBytes) * 2 ^ 64 by ring,
        Int.add_mul_emod_self_right]
  · rw [show p64 + (h * (p88 - 2 ^ 64) + b * p96 + lin) * elemBytes =
        (p64 + (b * p96 + h * p88 + lin) * elemBytes) + (-h * elemBytes) * 2 ^ 64 by ring,
        Int.add_mul_emod_self_right]
  · rw [show p64 + (h * (p88 - 2 ^ 64) + b * (p96 - 2 ^ 64) + lin) * elemBytes =
        (p64 + (b * p96 + h * p88 + lin) * elemBytes) + (-(h + b) * elemBytes) * 2 ^ 64 by ring,
        Int.add_mul_emod_self_right]

private theorem toSigned_w32_eq {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 31) :
    toSigned .w32 x = x := by
  unfold toSigned
  split_ifs with h
  · simp [Width.bits] at h; omega
  · rfl

private theorem toSigned_w32_of_mod {x : ℤ} (hlo : -(2 ^ 31 : ℤ) ≤ x) (hhi : x < 2 ^ 31) :
    toSigned .w32 (x % 2 ^ 32) = x := by
  unfold toSigned; simp only [Width.bits]
  by_cases h0 : 0 ≤ x
  · have hm : x % 2 ^ 32 = x := Int.emod_eq_of_lt h0 (by omega)
    rw [hm]; split_ifs <;> omega
  · have hm : x % 2 ^ 32 = x + 2 ^ 32 := by omega
    rw [hm]; split_ifs <;> omega

private theorem toSigned_w64_cases (x : ℤ) :
    toSigned .w64 x = x ∨ toSigned .w64 x = x - 2 ^ 64 := by
  unfold toSigned
  split_ifs
  · right; simp [Width.bits]
  · left; rfl

private theorem toSigned_w64_emod (x : ℤ) : toSigned .w64 x % 2 ^ 64 = x % 2 ^ 64 := by
  rcases toSigned_w64_cases x with h | h
  · rw [h]
  · rw [h, show x - 2 ^ 64 = x + (-1) * 2 ^ 64 by ring, Int.add_mul_emod_self_right]

private theorem mul_toSigned_w64_emod (a b : ℤ) :
    (toSigned .w64 a * toSigned .w64 b) % 2 ^ 64 = (a * b) % 2 ^ 64 := by
  rw [Int.mul_emod, toSigned_w64_emod, toSigned_w64_emod, ← Int.mul_emod]

private theorem add_toSigned_w64_emod (a b : ℤ) :
    (toSigned .w64 a + toSigned .w64 b) % 2 ^ 64 = (a + b) % 2 ^ 64 := by
  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, ← Int.add_emod]

private theorem mul_add_mod64_signed (a b c d : ℤ) :
    (toSigned .w64 (toSigned .w64 a * toSigned .w64 b % 2 ^ 64) +
     toSigned .w64 (toSigned .w64 c * toSigned .w64 d % 2 ^ 64)) % 2 ^ 64 =
    (b * a + d * c) % 2 ^ 64 := by
  rw [add_toSigned_w64_emod, mul_toSigned_w64_emod a b, mul_toSigned_w64_emod c d,
    Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
  congr 1; ring

private theorem bitsOf_w32_and_one {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 32) :
    ((bitsOf .w32 x &&& bitsOf .w32 1 : ℕ) : ℤ) = x % 2 := by
  have hx : bitsOf .w32 x = x.toNat := by
    unfold bitsOf; simp only [Width.bits]
    rw [Int.emod_eq_of_lt h0 hlt]
  have h1 : bitsOf .w32 1 = 1 := by decide
  rw [hx, h1, Nat.and_one_is_mod]
  have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  omega

private theorem add_shl2_mod64 (p64 hb lin : ℤ)
    (hp64 : 0 ≤ p64 ∧ p64 < 2 ^ 64) (hlin : 0 ≤ lin ∧ lin < 2 ^ 31) :
    ((Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (hb % 2 ^ 64) (lin % 2 ^ 64)).bind fun v =>
      (Fn2.eval (.shl { basic := .b, width := .w64 }) v 2).bind fun vs =>
        Fn2.eval (.ibin .add { basic := .s, width := .w64 }) p64 vs) =
    some ((p64 + (hb + lin) * 4) % 2 ^ 64) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq]
  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
  have h4 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hw64, h4]
  simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]

private theorem add_shl2_c_mw_mod64 (p64 hb c baseOff : ℤ)
    (hp64 : 0 ≤ p64 ∧ p64 < 2 ^ 64) (hc : 0 ≤ c ∧ c < 2 ^ 31) (hb0 : 0 ≤ baseOff ∧ baseOff < 2 ^ 31) :
    ((Fn2.eval (.shl { basic := .b, width := .w64 }) (hb % 2 ^ 64) 2).bind fun vs =>
      (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) p64 vs).bind fun va =>
        (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
          Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb ((baseOff * 4) % 2 ^ 64)) =
    some ((p64 + hb * 4 + c + baseOff * 4) % 2 ^ 64) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq]
  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
  have h4 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hw64, h4]
  simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]

/-! ## 3. Concrete Precondition Extraction & Output Cell Bridges -/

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
    have hload : MemRead.load L.param off w = some (.int z) := by unfold MemRead.load; rw [hc]; rfl
    have hint : MemRead.intAt? L.param off w = some z := by simp [MemRead.intAt?, hload]
    have hp : paramInt L off w = z := by simp [paramInt, Mem.intAt?, hint]
    rw [← hp] at hload hint h0 hlt
    exact ⟨hload, hint, h0, hlt⟩

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hB_pos      : 0 < sz.B
  hHk_pos     : 0 < sz.Hk
  hgx         : L.nctaid.x = sz.NN * (sz.Hk * sz.G) * sz.B
  hgy         : L.nctaid.y = 1
  hgz         : L.nctaid.z = 1
  hload_0     : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_16    : MemRead.load L.param 16 .w32 = some (.int (paramInt L 16 .w32))
  hload_64    : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_88    : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hload_96    : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hload_972   : MemRead.load L.param 972 .w32 = some (.int (paramInt L 972 .w32))
  hload_1088  : MemRead.load L.param 1088 .w64 = some (.int (paramInt L 1088 .w64))
  hload_1112  : MemRead.load L.param 1112 .w64 = some (.int (paramInt L 1112 .w64))
  hload_1120  : MemRead.load L.param 1120 .w64 = some (.int (paramInt L 1120 .w64))
  hload_1128  : MemRead.load L.param 1128 .w64 = some (.int (paramInt L 1128 .w64))
  hload_1152  : MemRead.load L.param 1152 .w64 = some (.int (paramInt L 1152 .w64))
  hload_1160  : MemRead.load L.param 1160 .w64 = some (.int (paramInt L 1160 .w64))
  hload_1168  : MemRead.load L.param 1168 .w32 = some (.int (paramInt L 1168 .w32))
  hload_1172  : MemRead.load L.param 1172 .w32 = some (.int (paramInt L 1172 .w32))
  hload_1176  : MemRead.load L.param 1176 .w32 = some (.int (paramInt L 1176 .w32))
  hload_1280  : MemRead.load L.param 1280 .w32 = some (.int (paramInt L 1280 .w32))
  hload_1284  : MemRead.load L.param 1284 .w32 = some (.int (paramInt L 1284 .w32))
  hload_1288  : MemRead.load L.param 1288 .w32 = some (.int (paramInt L 1288 .w32))
  hload_1292  : MemRead.load L.param 1292 .w32 = some (.int (paramInt L 1292 .w32))
  hload_1296  : MemRead.load L.param 1296 .w32 = some (.int (paramInt L 1296 .w32))
  hload_1300  : MemRead.load L.param 1300 .w32 = some (.int (paramInt L 1300 .w32))
  hload_1304  : MemRead.load L.param 1304 .w32 = some (.int (paramInt L 1304 .w32))
  hload_1308  : MemRead.load L.param 1308 .w32 = some (.int (paramInt L 1308 .w32))
  hload_1312  : MemRead.load L.param 1312 .w32 = some (.int (paramInt L 1312 .w32))
  hload_1316  : MemRead.load L.param 1316 .w32 = some (.int (paramInt L 1316 .w32))
  hload_1320  : MemRead.load L.param 1320 .w32 = some (.int (paramInt L 1320 .w32))
  hload_1324  : MemRead.load L.param 1324 .w32 = some (.int (paramInt L 1324 .w32))
  hload_1328  : MemRead.load L.param 1328 .w32 = some (.int (paramInt L 1328 .w32))
  hint_64     : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hint_88     : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hint_96     : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_1088   : MemRead.intAt? L.param 1088 .w64 = some (paramInt L 1088 .w64)
  hint_1112   : MemRead.intAt? L.param 1112 .w64 = some (paramInt L 1112 .w64)
  hint_1120   : MemRead.intAt? L.param 1120 .w64 = some (paramInt L 1120 .w64)
  hint_1128   : MemRead.intAt? L.param 1128 .w64 = some (paramInt L 1128 .w64)
  hint_1152   : MemRead.intAt? L.param 1152 .w64 = some (paramInt L 1152 .w64)
  hint_1160   : MemRead.intAt? L.param 1160 .w64 = some (paramInt L 1160 .w64)
  hp64_rng    : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits
  hp88_rng    : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ Width.w64.bits
  hp96_rng    : 0 ≤ paramInt L 96 .w64 ∧ paramInt L 96 .w64 < 2 ^ Width.w64.bits
  hp1088_rng  : 0 ≤ paramInt L 1088 .w64 ∧ paramInt L 1088 .w64 < 2 ^ Width.w64.bits
  hp1112_rng  : 0 ≤ paramInt L 1112 .w64 ∧ paramInt L 1112 .w64 < 2 ^ Width.w64.bits
  hp1120_rng  : 0 ≤ paramInt L 1120 .w64 ∧ paramInt L 1120 .w64 < 2 ^ Width.w64.bits
  hp1128_rng  : 0 ≤ paramInt L 1128 .w64 ∧ paramInt L 1128 .w64 < 2 ^ Width.w64.bits
  hp1152_rng  : 0 ≤ paramInt L 1152 .w64 ∧ paramInt L 1152 .w64 < 2 ^ Width.w64.bits
  hp1160_rng  : 0 ≤ paramInt L 1160 .w64 ∧ paramInt L 1160 .w64 < 2 ^ Width.w64.bits
  hp1172_rng  : 0 ≤ paramInt L 1172 .w32 ∧ paramInt L 1172 .w32 < 2 ^ Width.w32.bits
  hp1176_rng  : 0 ≤ paramInt L 1176 .w32 ∧ paramInt L 1176 .w32 < 2 ^ Width.w32.bits
  hp1284_rng  : 0 ≤ paramInt L 1284 .w32 ∧ paramInt L 1284 .w32 < 2 ^ Width.w32.bits
  hp1288_rng  : 0 ≤ paramInt L 1288 .w32 ∧ paramInt L 1288 .w32 < 2 ^ Width.w32.bits
  hp1296_rng  : 0 ≤ paramInt L 1296 .w32 ∧ paramInt L 1296 .w32 < 2 ^ Width.w32.bits
  hp1300_rng  : 0 ≤ paramInt L 1300 .w32 ∧ paramInt L 1300 .w32 < 2 ^ Width.w32.bits
  hp1308_rng  : 0 ≤ paramInt L 1308 .w32 ∧ paramInt L 1308 .w32 < 2 ^ Width.w32.bits
  hp1312_rng  : 0 ≤ paramInt L 1312 .w32 ∧ paramInt L 1312 .w32 < 2 ^ Width.w32.bits
  hp1320_rng  : 0 ≤ paramInt L 1320 .w32 ∧ paramInt L 1320 .w32 < 2 ^ Width.w32.bits
  hp1324_rng  : 0 ≤ paramInt L 1324 .w32 ∧ paramInt L 1324 .w32 < 2 ^ Width.w32.bits
  hp16_eq     : paramInt L 16 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hp972_eq    : paramInt L 972 .w32 = 0
  hp992_eq    : paramInt L 992 .w32 = (sz.B : ℤ)
  hseqq_eq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32
  hseqq_pos   : 0 < paramInt L 0 .w32
  hseqq_le    : paramInt L 0 .w32 ≤ 1048576
  hseqk_pos   : 0 < sz.seqlen_k ⟨0, hB_pos⟩
  hseqk_le    : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576
  hNM_eq      : (sz.NM : ℤ) = (paramInt L 0 .w32 + 63) / 64
  hNN_eq      : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128
  hp1168_eq   : paramInt L 1168 .w32 = (sz.G : ℤ)
  hG_lt31     : (sz.G : ℤ) < 2 ^ 31
  hp1280_eq   : paramInt L 1280 .w32 = ((sz.Hk * sz.G : ℕ) : ℤ)
  hH_lt31     : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31
  hB_lt31     : (sz.B : ℤ) < 2 ^ 31
  hp1292_pos  : 1 ≤ paramInt L 1292 .w32
  hp1292_lt31 : paramInt L 1292 .w32 < 2 ^ 31
  hp1304_eq   : paramInt L 1304 .w32 = paramInt L 1292 .w32 * (sz.NN : ℤ)
  hp1304_lt31 : paramInt L 1304 .w32 < 2 ^ 31
  hp1328_eq   : paramInt L 1328 .w32 = (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32
  hp1316_eq   : paramInt L 1316 .w32 =
    if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
    else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32
  hp1316_lt31 : paramInt L 1316 .w32 < 2 ^ 31
  hfd_ep_s    : 1 < (sz.G : ℤ) → paramInt L 1176 .w32 ≤ 32
  hfd_ep      : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < (sz.G : ℤ) →
    (if (sz.G : ℤ) = 1 then n else (n * paramInt L 1172 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1176 .w32).toNat) = n / (sz.G : ℤ)
  hfd_head_s  : 1 < ((sz.Hk * sz.G : ℕ) : ℤ) → paramInt L 1288 .w32 ≤ 32
  hfd_head    : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < ((sz.Hk * sz.G : ℕ) : ℤ) →
    (if ((sz.Hk * sz.G : ℕ) : ℤ) = 1 then n else (n * paramInt L 1284 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1288 .w32).toNat) = n / ((sz.Hk * sz.G : ℕ) : ℤ)
  hfd_l2m_s   : 1 < paramInt L 1292 .w32 → paramInt L 1300 .w32 ≤ 32
  hfd_l2m     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1292 .w32 →
    (if paramInt L 1292 .w32 = 1 then n else (n * paramInt L 1296 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1300 .w32).toNat) = n / paramInt L 1292 .w32
  hfd_l2M_s   : 1 < paramInt L 1304 .w32 → paramInt L 1312 .w32 ≤ 32
  hfd_l2M     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1304 .w32 →
    (if paramInt L 1304 .w32 = 1 then n else (n * paramInt L 1308 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1312 .w32).toNat) = n / paramInt L 1304 .w32
  hfd_l2r_s   : 1 < paramInt L 1316 .w32 → paramInt L 1324 .w32 ≤ 32
  hfd_l2r     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1316 .w32 →
    (if paramInt L 1316 .w32 = 1 then n else (n * paramInt L 1320 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1324 .w32).toNat) = n / paramInt L 1316 .w32
  hshQacc     : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) ∧
                (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some ((sz.Hk * sz.G : ℕ) : ℤ) ∧
                (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  hshKacc     : (MemRead.intAt? L.param 1096 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) ∧
                (MemRead.intAt? L.param 1100 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 1104 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  hshVacc     : (MemRead.intAt? L.param 1136 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) ∧
                (MemRead.intAt? L.param 1140 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 1144 .w32).map (signedBits .w32) = some (sz.B : ℤ)

set_option maxHeartbeats 8000000 in
private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    ConcretePreFacts L sz := by
  have p0    := cuda_param_facts hC "mainloop.shape_Q[0]" 0 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p16   := cuda_param_facts hC "mainloop.shape_K[0]" 16 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p64   := cuda_param_facts hC "mainloop.mdQaccum" 64 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p88   := cuda_param_facts hC "mainloop.stride_dQaccum[1]" 88 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p96   := cuda_param_facts hC "mainloop.stride_dQaccum[2]" 96 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p104  := cuda_param_facts hC "mainloop.qhead_per_khead_divmod.divisor" 104 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p972  := cuda_param_facts hC "mainloop.window_size_right" 972 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p992  := cuda_param_facts hC "mainloop.num_batch" 992 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1088 := cuda_param_facts hC "epilogue.mdKaccum" 1088 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1112 := cuda_param_facts hC "epilogue.mdKaccum.stride[1]" 1112 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1120 := cuda_param_facts hC "epilogue.mdKaccum.stride[2]" 1120 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1128 := cuda_param_facts hC "epilogue.mdVaccum" 1128 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1152 := cuda_param_facts hC "epilogue.mdVaccum.stride[1]" 1152 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1160 := cuda_param_facts hC "epilogue.mdVaccum.stride[2]" 1160 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1168 := cuda_param_facts hC "epilogue.qhead_per_khead_divmod.divisor" 1168 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1172 := cuda_param_facts hC "epilogue.qhead_per_khead_divmod.multiplier" 1172 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1176 := cuda_param_facts hC "epilogue.qhead_per_khead_divmod.shift_right" 1176 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1268 := cuda_param_facts hC "scheduler.block_divmod.divisor" 1268 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1280 := cuda_param_facts hC "scheduler.head_divmod.divisor" 1280 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1284 := cuda_param_facts hC "scheduler.head_divmod.multiplier" 1284 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1288 := cuda_param_facts hC "scheduler.head_divmod.shift_right" 1288 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1292 := cuda_param_facts hC "scheduler.l2_minor_divmod.divisor" 1292 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1296 := cuda_param_facts hC "scheduler.l2_minor_divmod.multiplier" 1296 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1300 := cuda_param_facts hC "scheduler.l2_minor_divmod.shift_right" 1300 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1304 := cuda_param_facts hC "scheduler.l2_major_divmod.divisor" 1304 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1308 := cuda_param_facts hC "scheduler.l2_major_divmod.multiplier" 1308 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1312 := cuda_param_facts hC "scheduler.l2_major_divmod.shift_right" 1312 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1316 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.divisor" 1316 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1320 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.multiplier" 1320 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1324 := cuda_param_facts hC "scheduler.l2_minor_residual_divmod.shift_right" 1324 (.int .w32 false) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p1328 := cuda_param_facts hC "scheduler.num_hb_quotient" 1328 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  rcases hpre.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, hsk_bound⟩
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hq, _hk, _hv, hv_seqq, hv_seqk, _hsc, _hscl2, _hscap, _hwl, _hwr,
    _hdo, _hlse, _hdpsum, _hdqacc, _hdkacc, _hdvacc, _hdk, _hdv,
    _hsemq, _hsemkv, hv_pos, _htile, _hvarlen, hv_causal,
    hv_B, hv_Hk, hv_G, _hv_D, _hv_Dv, hv_NM, hv_NN,
    hv_shapes, hv_dkvacc_sh, _hv_dkv_sh, hv_epout, _halign, _hv_tma_dkv, _hv_tma_in, _hv_dle,
    _hv_fdm1, _hfdm2, hv_fdm3, _hhw, hv_sched, hv_fdm4, _hscb, hv_g, _hblk⟩
  clear _hq _hk _hv _hsc _hscl2 _hscap _hwl _hwr _hdo _hlse _hdpsum _hdqacc _hdkacc _hdvacc
    _hdk _hdv _hsemq _hsemkv _htile _hvarlen _hv_D _hv_Dv _hv_dkv_sh _halign
    _hv_tma_dkv _hv_tma_in _hv_dle _hv_fdm1 _hfdm2 _hhw _hscb _hblk
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_pos hv_causal hv_g hv_shapes hv_dkvacc_sh hv_epout hv_fdm3 hv_sched hv_fdm4
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_pos hv_causal hv_g hv_shapes hv_dkvacc_sh hv_epout hv_fdm3 hv_sched hv_fdm4
  simp only [expr_get_lit0, expr_get_lit1, expr_get_lit2, expr_get_lit3,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
    Option.isSome_some, ite_true, ite_false, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.add_zero, zero_add,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.some.injEq,
    Spec.Lowering.SrcValue.int.injEq, Spec.Lowering.SrcValue.toInt,
    Spec.Lowering.intOp, Spec.Lowering.cmpOp,
    Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
    reduceCtorEq, false_and, or_false, exists_false, ne_eq, not_true_eq_false,
    PtxSem.Semantics.Launch.sreg, Spec.Lowering.ite_one_zero_eq_one,
    Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, Int.ofNat_eq_natCast, Int.toNat_natCast,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceEq, Int.reduceLT, Int.reduceLE, Int.reduceToNat,
    p0.2.1, p16.2.1, p104.2.1, p992.2.1]
    at hv_B hv_Hk hv_G hv_NM hv_NN hv_g
  have hB_s : signedBits .w32 (paramInt L 992 .w32) = (sz.B : ℤ) := hv_B
  obtain ⟨hB_lt31', hp992_eq⟩ := signedBits_eq_of_nonneg p992.2.2.1 p992.2.2.2 (Nat.cast_nonneg _) hB_s
  have hB_lt31 : (sz.B : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hB_lt31'; omega
  obtain ⟨r24, hr24, hs24⟩ := opt_map_signed_eq_int hv_Hk
  have hG_s : signedBits .w32 (paramInt L 104 .w32) = (sz.G : ℤ) := hv_G
  obtain ⟨hG_lt31', _⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg _) hG_s
  have hG_lt31 : (sz.G : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hG_lt31'; omega
  simp only [ite_true] at hv_pos hv_shapes hv_causal hv_sched hv_fdm4
  structural_split_ands hv_pos => [hpos0, hpos1, hpos2, hpos3]
  have ev_lit0 : eval binding params L M₀ (Layout.Expr.lit 0) = some (.int 0) := rfl
  have ev_lit1 : eval binding params L M₀ (Layout.Expr.lit 1) = some (.int 1) := rfl
  have ev_Q0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 0 .w32))) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some]
  have ev_K2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 2)) =
      some (.int (sz.Hk : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr24, Option.map_some, hs24]
  have ev_B : eval binding params L M₀ (Layout.Expr.var "mainloop.num_batch") = some (.int (sz.B : ℤ)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p992.2.1, Option.map_some, hB_s]
  have hseqq_s_pos : 0 < signedBits .w32 (paramInt L 0 .w32) := loweredEvalNz_lt_int hpos0 ev_lit0 ev_Q0_raw
  have hseqq_eq_raw : signedBits .w32 (paramInt L 0 .w32) = paramInt L 0 .w32 := by
    unfold signedBits at hseqq_s_pos ⊢; split_ifs at hseqq_s_pos ⊢ <;> omega
  have hseqq_pos : 0 < paramInt L 0 .w32 := by omega
  have hHk_pos : 0 < sz.Hk := by have := loweredEvalNz_lt_int hpos3 ev_lit0 ev_K2; omega
  have ⟨r12, hr12, hr12_pos⟩ : ∃ r12, MemRead.intAt? L.param 12 .w32 = some r12 ∧ 0 < signedBits .w32 r12 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hpos1
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, SrcValue.toInt] at hv
    cases h12 : MemRead.intAt? L.param 12 .w32 with
    | none => simp [h12] at hv
    | some r12 =>
      simp only [h12, Option.map_some, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
      subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
      split_ifs at hzv with hlt
      · exact ⟨r12, rfl, hlt⟩
      · omega
  have hr16_pos : 0 < signedBits .w32 (paramInt L 16 .w32) := by
    have ev_K0_r : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
        some (.int (signedBits .w32 (paramInt L 16 .w32))) := by
      simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p16.2.1, Option.map_some]
    exact loweredEvalNz_lt_int hpos2 ev_lit0 ev_K0_r
  have hseqk_eq_raw : signedBits .w32 (paramInt L 16 .w32) = paramInt L 16 .w32 := by
    unfold signedBits at hr16_pos ⊢; split_ifs at hr16_pos ⊢ <;> omega
  have hNM_eq : (sz.NM : ℤ) = (paramInt L 0 .w32 + 63) / 64 := by
    rw [hseqq_eq_raw] at hv_NM
    have htd : (paramInt L 0 .w32 + 64 - 1).tdiv 64 = (paramInt L 0 .w32 + 63) / 64 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hNN_eq_raw : (sz.NN : ℤ) = (paramInt L 16 .w32 + 127) / 128 := by
    rw [hseqk_eq_raw] at hv_NN
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (paramInt L 16 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hp972_eq : paramInt L 972 .w32 = 0 := by
    have hcc := loweredHolds_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_causal
    obtain ⟨_, hwr0⟩ := loweredHolds_and_nz hcc
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hwr0 ev_lit0
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p972.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p972.2.2.1 p972.2.2.2 (le_refl 0) hza).2
  structural_split_ands hv_shapes => [hQ2_mul, hQ3_eq_B, _, _, _, _, _, _, _, _, _, hshLSE0, _, _, hshQacc0, hshQacc1, hshQacc2, _, _]
  obtain ⟨r8, hr8, hs8⟩ : ∃ r8, MemRead.intAt? L.param 8 .w32 = some r8 ∧ signedBits .w32 r8 = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hQ2_mul
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr24, p104.2.1, Option.map_some, hs24, hG_s] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by rw [hs, ← hzb]; push_cast; rfl⟩
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 2)) =
      some (.int ((sz.Hk * sz.G : ℕ) : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr8, Option.map_some, hs8]
  have hB_pos : 0 < sz.B := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ3_eq_B ev_B
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr12, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; omega
  -- LPT scheduler equations
  obtain ⟨_, hv_sched_c⟩ := loweredHolds_and_nz hv_sched
  have hv_sched_c' := loweredEvalNz_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_sched_c
  obtain ⟨hs_tot, hv_sched_c1⟩ := loweredEvalNz_and hv_sched_c'
  obtain ⟨hs_blk, hv_sched_c2⟩ := loweredEvalNz_and hv_sched_c1
  obtain ⟨hs_head, hv_sched_c3⟩ := loweredEvalNz_and hv_sched_c2
  obtain ⟨hs_l2m_pos, hv_sched_c4⟩ := loweredEvalNz_and hv_sched_c3
  obtain ⟨hs_l2M, hv_sched_c5⟩ := loweredEvalNz_and hv_sched_c4
  obtain ⟨hs_q, hs_l2r⟩ := loweredEvalNz_and hv_sched_c5
  obtain ⟨r1264, hr1264, hs1264⟩ : ∃ r1264, MemRead.intAt? L.param 1264 .w32 = some r1264 ∧
      signedBits .w32 r1264 = (sz.NN : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_tot
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceSub, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p16.2.1, hr8, p992.2.1, Option.map_some, hseqk_eq_raw, hs8, hB_s] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by rw [hs, ← hzb, htd]⟩
  have hgx : L.nctaid.x = sz.NN * (sz.Hk * sz.G) * sz.B := by
    have hgx' := hv_g.1
    simp only [not_false_eq_true, ite_true, hr1264, hs1264, Option.map_some, Option.bind_some, Option.some.injEq,
      SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq,
      not_true_eq_false, ite_false, Spec.Lowering.ite_one_zero_eq_one] at hgx'
    exact_mod_cast (show (L.nctaid.x : ℤ) = ((sz.NN * (sz.Hk * sz.G) * sz.B : ℕ) : ℤ) by push_cast at hgx' ⊢; exact hgx')
  have hgy : L.nctaid.y = 1 := by
    have hgy' := hv_g.2.1
    simp only [not_false_eq_true, ite_true, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hgy'
    omega
  have hgz : L.nctaid.z = 1 := by
    have hgz' := hv_g.2.2
    simp only [not_false_eq_true, ite_true, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hgz'
    omega
  have hp1268_s : signedBits .w32 (paramInt L 1268 .w32) = (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_blk
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceSub, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p1268.2.1, p16.2.1, Option.map_some, hseqk_eq_raw] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hp1280_s : signedBits .w32 (paramInt L 1280 .w32) = ((sz.Hk * sz.G : ℕ) : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hs_head ev_Q2
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1280.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; exact hza
  obtain ⟨hH_lt31', hp1280_eq⟩ := signedBits_eq_of_nonneg p1280.2.2.1 p1280.2.2.2 (Nat.cast_nonneg _) hp1280_s
  have hH_lt31 : ((sz.Hk * sz.G : ℕ) : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hH_lt31'; omega
  have ev_l2m_raw : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") =
      some (.int (signedBits .w32 (paramInt L 1292 .w32))) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1292.2.1, Option.map_some]
  have hp1292_s_pos : 1 ≤ signedBits .w32 (paramInt L 1292 .w32) := loweredEvalNz_le_int hs_l2m_pos ev_lit1 ev_l2m_raw
  have hp1292_s_eq : signedBits .w32 (paramInt L 1292 .w32) = paramInt L 1292 .w32 := by
    unfold signedBits at hp1292_s_pos ⊢; split_ifs at hp1292_s_pos ⊢ <;> omega
  have hp1292_pos : 1 ≤ paramInt L 1292 .w32 := by omega
  have hp1292_lt31 : paramInt L 1292 .w32 < 2 ^ 31 := by
    have hlt32 := p1292.2.2.2
    unfold signedBits at hp1292_s_pos; simp only [Width.bits] at hp1292_s_pos hlt32
    split_ifs at hp1292_s_pos <;> omega
  have hp1304_s : signedBits .w32 (paramInt L 1304 .w32) = paramInt L 1292 .w32 * (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2M
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1304.2.1, p1292.2.1, p1268.2.1, Option.map_some,
      hp1292_s_eq, hp1268_s] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; rw [hza, ← hzb]
  obtain ⟨hp1304_lt31', hp1304_eq⟩ := signedBits_eq_of_nonneg p1304.2.2.1 p1304.2.2.2 (mul_nonneg p1292.2.2.1 (Nat.cast_nonneg _)) hp1304_s
  have hp1304_lt31 : paramInt L 1304 .w32 < 2 ^ 31 := by simp only [Width.bits] at hp1304_lt31'; omega
  have hp1328_eq : paramInt L 1328 .w32 = (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_q
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1328.2.1, hr8, p992.2.1, p1292.2.1,
      Option.map_some, hs8, hB_s, hp1292_s_eq, show paramInt L 1292 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva; subst hvb
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)).tdiv (paramInt L 1292 .w32) =
        (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 :=
      Int.tdiv_eq_ediv_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hnn : 0 ≤ (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 :=
      Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by omega)
    exact (signedBits_eq_of_nonneg p1328.2.2.1 p1328.2.2.2 hnn (by rw [hza, ← hzb, htd])).2
  have hp1316_s : signedBits .w32 (paramInt L 1316 .w32) =
      if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
      else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2r
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.cmpOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1316.2.1, hr8, p992.2.1, p1292.2.1,
      Option.map_some, hs8, hB_s, hp1292_s_eq, show paramInt L 1292 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva
    simp only [SrcValue.toInt, Option.some.injEq] at hza
    have htm : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)).tmod (paramInt L 1292 .w32) =
        (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 :=
      Int.tmod_eq_emod_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [htm] at hvb
    by_cases hm0 : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0
    · simp only [hm0, ite_true] at hvb ⊢
      split_ifs at hvb
      · rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb; omega
      · omega
    · simp only [hm0, ite_false, ne_eq, not_true_eq_false, Option.some.injEq] at hvb ⊢
      subst hvb; simp only [SrcValue.toInt, Option.some.injEq] at hzb; rw [hza, ← hzb]
  have hp1316_nn : 0 ≤ (if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
      else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32) := by
    split_ifs
    · omega
    · exact Int.emod_nonneg _ (by omega)
  have hp1316_eq : paramInt L 1316 .w32 =
      if (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 = 0 then 1
      else (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 :=
    (signedBits_eq_of_nonneg p1316.2.2.1 p1316.2.2.2 hp1316_nn hp1316_s).2
  have hp1316_lt31 : paramInt L 1316 .w32 < 2 ^ 31 := by
    rw [hp1316_eq]; split_ifs
    · omega
    · have : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) % paramInt L 1292 .w32 < paramInt L 1292 .w32 :=
        Int.emod_lt_of_pos _ (by omega)
      omega
  -- 4 scheduler fastDivmods
  have hv_fdm4' := loweredHolds_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_fdm4
  structural_split_ands hv_fdm4' => [_hfd_blk, hfd_head_raw, hfd_l2m_raw, hfd_l2M_raw, hfd_l2r_raw]
  have ev_hd_d : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = some (.int ((sz.Hk * sz.G : ℕ) : ℤ)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1280.2.1, Option.map_some, hp1280_s]
  have ev_hd_m : eval binding params L M₀ (.var "scheduler.head_divmod.multiplier") = some (.int (paramInt L 1284 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1284.2.1, Option.map_some]
  have ev_hd_s : eval binding params L M₀ (.var "scheduler.head_divmod.shift_right") = some (.int (paramInt L 1288 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1288.2.1, Option.map_some]
  have ev_l2m_d : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") = some (.int (paramInt L 1292 .w32)) := by
    rw [ev_l2m_raw, hp1292_s_eq]
  have ev_l2m_m : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.multiplier") = some (.int (paramInt L 1296 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1296.2.1, Option.map_some]
  have ev_l2m_s : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.shift_right") = some (.int (paramInt L 1300 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1300.2.1, Option.map_some]
  have ev_l2M_d : eval binding params L M₀ (.var "scheduler.l2_major_divmod.divisor") = some (.int (paramInt L 1304 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1304.2.1, Option.map_some, hp1304_s, ← hp1304_eq]
  have ev_l2M_m : eval binding params L M₀ (.var "scheduler.l2_major_divmod.multiplier") = some (.int (paramInt L 1308 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1308.2.1, Option.map_some]
  have ev_l2M_s : eval binding params L M₀ (.var "scheduler.l2_major_divmod.shift_right") = some (.int (paramInt L 1312 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1312.2.1, Option.map_some]
  have ev_l2r_d : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.divisor") = some (.int (paramInt L 1316 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1316.2.1, Option.map_some, hp1316_s, ← hp1316_eq]
  have ev_l2r_m : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.multiplier") = some (.int (paramInt L 1320 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1320.2.1, Option.map_some]
  have ev_l2r_s : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.shift_right") = some (.int (paramInt L 1324 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1324.2.1, Option.map_some]
  obtain ⟨hfd_head_s, hfd_head⟩ := loweredEvalNz_fastDivmod ev_hd_d ev_hd_m ev_hd_s p1288.2.2.1 hH_lt31 hfd_head_raw
  obtain ⟨hfd_l2m_s, hfd_l2m⟩ := loweredEvalNz_fastDivmod ev_l2m_d ev_l2m_m ev_l2m_s p1300.2.2.1 hp1292_lt31 hfd_l2m_raw
  obtain ⟨hfd_l2M_s, hfd_l2M⟩ := loweredEvalNz_fastDivmod ev_l2M_d ev_l2M_m ev_l2M_s p1312.2.2.1 hp1304_lt31 hfd_l2M_raw
  obtain ⟨hfd_l2r_s, hfd_l2r⟩ := loweredEvalNz_fastDivmod ev_l2r_d ev_l2r_m ev_l2r_s p1324.2.2.1 hp1316_lt31 hfd_l2r_raw
  -- Epilogue GQA accum shapes & fastDivmod
  simp only [ite_true] at hv_epout
  obtain ⟨hep1, _⟩ := loweredHolds_and_nz hv_epout
  have hp1088_nz : paramInt L 1088 .w64 ≠ 0 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hep1
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1088.2.1, Option.map_some, SrcValue.toInt] at hv
    split_ifs at hv with hp
    · exact hp
    · rcases Option.some.inj hv with rfl; simp [SrcValue.toInt] at hzv; omega
  have hdkacc_cond : LoweredEvalNz binding params L M₀ (Layout.Expr.var "epilogue.ptr_dKaccum") :=
    ⟨.pointer (paramInt L 1088 .w64) (.float .fp32), by
      simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
        String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
        Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_false, p1088.2.1, Option.map_some],
      paramInt L 1088 .w64, rfl, hp1088_nz⟩
  have hv_dkvacc_sh' := loweredHolds_ite_nz hdkacc_cond hv_dkvacc_sh
  have hv_fdm3' := loweredHolds_ite_nz hdkacc_cond hv_fdm3
  clear hv_dkvacc_sh hv_fdm3 hv_epout
  simp only [ite_true] at hv_dkvacc_sh' hv_fdm3'
  structural_split_ands hv_dkvacc_sh' => [hshKacc0, hshKacc1, hshKacc2, hshVacc0, hshVacc1, hshVacc2, hG_ep_eq, _]
  have hp1168_eq : paramInt L 1168 .w32 = (sz.G : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hG_ep_eq
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p104.2.1, p1168.2.1, Option.map_some, hG_s] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have h1168_s : signedBits .w32 (paramInt L 1168 .w32) = (sz.G : ℤ) := by omega
    obtain ⟨_, hraw⟩ := signedBits_eq_of_nonneg p1168.2.2.1 p1168.2.2.2 (Nat.cast_nonneg _) h1168_s
    omega
  have ev_ep_d : eval binding params L M₀ (.var "epilogue.qhead_per_khead_divmod.divisor") = some (.int (sz.G : ℤ)) := by
    have h1168_s : signedBits .w32 (paramInt L 1168 .w32) = (sz.G : ℤ) := by
      unfold signedBits; split_ifs <;> omega
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1168.2.1, Option.map_some, h1168_s]
  have ev_ep_m : eval binding params L M₀ (.var "epilogue.qhead_per_khead_divmod.multiplier") = some (.int (paramInt L 1172 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1172.2.1, Option.map_some]
  have ev_ep_s : eval binding params L M₀ (.var "epilogue.qhead_per_khead_divmod.shift_right") = some (.int (paramInt L 1176 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1176.2.1, Option.map_some]
  obtain ⟨hfd_ep_s, hfd_ep⟩ := loweredHolds_fastDivmod ev_ep_d ev_ep_m ev_ep_s p1176.2.2.1 (by omega) hv_fdm3'
  have hseqq_eq : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32 := by
    intro b; have hb := hv_seqq ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_Q0_raw, hseqq_eq_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have ev_K0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
      some (.int (paramInt L 16 .w32)) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p16.2.1, Option.map_some, hseqk_eq_raw]
  have hseqk_r16 : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = paramInt L 16 .w32 := by
    intro b; have hb := hv_seqk ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_K0_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have hp16_eq : paramInt L 16 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := (hseqk_r16 ⟨0, hB_pos⟩).symm
  have hseqq0_eq : (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ) = paramInt L 0 .w32 := hseqq_eq ⟨0, hB_pos⟩
  have hseqq_le : paramInt L 0 .w32 ≤ 1048576 := by have := (hsq_bound ⟨0, hB_pos⟩).2; omega
  have hseqk_pos : 0 < sz.seqlen_k ⟨0, hB_pos⟩ := by omega
  have hseqk_le : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576 := (hsk_bound ⟨0, hB_pos⟩).2
  have hNN_eq : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128 := by rw [← hp16_eq]; exact hNN_eq_raw
  obtain ⟨r904, hr904, hs904⟩ : ∃ r904, MemRead.intAt? L.param 904 .w32 = some r904 ∧
      signedBits .w32 r904 = (sz.NM : ℤ) * 64 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshLSE0
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
      Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some, hseqq_eq_raw] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 0 .w32 + 64 - 1).tdiv 64 = (paramInt L 0 .w32 + 63) / 64 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by omega⟩
  have hshQacc0_eq : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshQacc0
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr904, Option.map_some, hs904] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs, hzb]
  have hshQacc1_eq : (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some ((sz.Hk * sz.G : ℕ) : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc1 ev_Q2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshQacc2_eq : (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  obtain ⟨r1096, hr1096, hs1096⟩ : ∃ r1096, MemRead.intAt? L.param 1096 .w32 = some r1096 ∧
      signedBits .w32 r1096 = (sz.NN : ℤ) * 128 * 128 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshKacc0
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub, Spec.Lowering.SrcValue.mul,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Int.ofNat_eq_natCast,
      Int.toNat_natCast, Int.reduceSub, Int.reduceMul, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p16.2.1, Option.map_some, hseqk_eq_raw] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (paramInt L 16 .w32 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by omega⟩
  have hshKacc0_eq : (MemRead.intAt? L.param 1096 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) := by
    simp [hr1096, hs1096]
  have hshKacc1_eq : (MemRead.intAt? L.param 1100 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshKacc1 ev_K2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshKacc2_eq : (MemRead.intAt? L.param 1104 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshKacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshVacc0_eq : (MemRead.intAt? L.param 1136 .w32).map (signedBits .w32) = some ((sz.NN : ℤ) * 128 * 128) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshVacc0
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr1096, Option.map_some, hs1096] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs, hzb]
  have hshVacc1_eq : (MemRead.intAt? L.param 1140 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshVacc1 ev_K2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshVacc2_eq : (MemRead.intAt? L.param 1144 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshVacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name,
      Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  exact {
    hB_pos, hHk_pos, hgx, hgy, hgz
    hload_0 := p0.1, hload_16 := p16.1, hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hload_972 := p972.1
    hload_1088 := p1088.1, hload_1112 := p1112.1, hload_1120 := p1120.1
    hload_1128 := p1128.1, hload_1152 := p1152.1, hload_1160 := p1160.1
    hload_1168 := p1168.1, hload_1172 := p1172.1, hload_1176 := p1176.1
    hload_1280 := p1280.1, hload_1284 := p1284.1, hload_1288 := p1288.1
    hload_1292 := p1292.1, hload_1296 := p1296.1, hload_1300 := p1300.1
    hload_1304 := p1304.1, hload_1308 := p1308.1, hload_1312 := p1312.1
    hload_1316 := p1316.1, hload_1320 := p1320.1, hload_1324 := p1324.1, hload_1328 := p1328.1
    hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1
    hint_1088 := p1088.2.1, hint_1112 := p1112.2.1, hint_1120 := p1120.2.1
    hint_1128 := p1128.2.1, hint_1152 := p1152.2.1, hint_1160 := p1160.2.1
    hp64_rng := p64.2.2, hp88_rng := p88.2.2, hp96_rng := p96.2.2
    hp1088_rng := p1088.2.2, hp1112_rng := p1112.2.2, hp1120_rng := p1120.2.2
    hp1128_rng := p1128.2.2, hp1152_rng := p1152.2.2, hp1160_rng := p1160.2.2
    hp1172_rng := p1172.2.2, hp1176_rng := p1176.2.2
    hp1284_rng := p1284.2.2, hp1288_rng := p1288.2.2
    hp1296_rng := p1296.2.2, hp1300_rng := p1300.2.2
    hp1308_rng := p1308.2.2, hp1312_rng := p1312.2.2
    hp1320_rng := p1320.2.2, hp1324_rng := p1324.2.2
    hp16_eq, hp972_eq, hp992_eq, hseqq_eq, hseqq_pos, hseqq_le, hseqk_pos, hseqk_le
    hNM_eq, hNN_eq, hp1168_eq, hG_lt31, hp1280_eq, hH_lt31, hB_lt31
    hp1292_pos, hp1292_lt31, hp1304_eq, hp1304_lt31, hp1328_eq, hp1316_eq, hp1316_lt31
    hfd_ep_s, hfd_ep, hfd_head_s, hfd_head, hfd_l2m_s, hfd_l2m, hfd_l2M_s, hfd_l2M, hfd_l2r_s, hfd_l2r
    hshQacc := ⟨hshQacc0_eq, hshQacc1_eq, hshQacc2_eq⟩
    hshKacc := ⟨hshKacc0_eq, hshKacc1_eq, hshKacc2_eq⟩
    hshVacc := ⟨hshVacc0_eq, hshVacc1_eq, hshVacc2_eq⟩
  }

private theorem dq_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 64 * 128, 1),
            (((sz.Hk * sz.G : ℕ) : ℤ), signedBits .w64 (paramInt L 88 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 96 .w64))] := by
  obtain ⟨r72, hr72, hs72⟩ := Option.map_eq_some_iff.mp F.hshQacc.1
  obtain ⟨r76, hr76, hs76⟩ := Option.map_eq_some_iff.mp F.hshQacc.2.1
  obtain ⟨r80, hr80, hs80⟩ := Option.map_eq_some_iff.mp F.hshQacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("mainloop.mdQaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr72, hr76, hr80, hs72, hs76, hs80, F.hint_88, F.hint_96,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dk_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "epilogue.mdKaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1112 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1120 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp F.hshKacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp F.hshKacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp F.hshKacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdKaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, F.hint_1112, F.hint_1120,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dv_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "epilogue.mdVaccum" =
      some [((sz.NN : ℤ) * 128 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1152 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1160 .w64))] := by
  obtain ⟨r0, hr0, hs0⟩ := Option.map_eq_some_iff.mp F.hshVacc.1
  obtain ⟨r1, hr1, hs1⟩ := Option.map_eq_some_iff.mp F.hshVacc.2.1
  obtain ⟨r2, hr2, hs2⟩ := Option.map_eq_some_iff.mp F.hshVacc.2.2
  unfold bufferDims
  have hrank : ((List.range 8).takeWhile fun k => (binding ("epilogue.mdVaccum" ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.takeWhile,
      toString, show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl,
      show Nat.repr 2 = "2" from rfl, show Nat.repr 3 = "3" from rfl,
      show Nat.repr 4 = "4" from rfl, show Nat.repr 5 = "5" from rfl,
      show Nat.repr 6 = "6" from rfl, show Nat.repr 7 = "7" from rfl,
      String.reduceAppend, reduceBindingIsSome, List.length_cons, List.length_nil]
  rw [hrank]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.mapM_cons, List.mapM_nil, toString,
    show Nat.repr 0 = "0" from rfl, show Nat.repr 1 = "1" from rfl, show Nat.repr 2 = "2" from rfl,
    String.reduceAppend, reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, SrcValue.toInt,
    hr0, hr1, hr2, hs0, hs1, hs2, F.hint_1152, F.hint_1160,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dq_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "mainloop.mdQaccum" = some (.pointer (paramInt L 64 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_64, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dk_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "epilogue.mdKaccum" = some (.pointer (paramInt L 1088 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_1088, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem dv_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "epilogue.mdVaccum" = some (.pointer (paramInt L 1128 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_1128, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem outputBufferCell_dq_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NM : ℤ) * 8192)
    (hh : 0 ≤ h ∧ h < ((sz.Hk * sz.G : ℕ) : ℤ))
    (hb : 0 ≤ b ∧ b < (sz.B : ℤ)) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 64 .w64 + (h * signedBits .w64 (paramInt L 88 .w64) +
        b * signedBits .w64 (paramInt L 96 .w64) + lin) * 4) .w32 := by
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.head _, Or.inl ?_⟩
  refine ⟨"mainloop.mdQaccum", rfl, paramInt L 64 .w64, .float .fp32, dq_accum_srcVar F, rfl,
    _, dq_accum_buffer_dims F, [lin, h, b],
    List.Forall₂.cons ⟨hlin.1, by omega⟩
      (List.Forall₂.cons ⟨hh.1, hh.2⟩
      (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
  simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
  ring

private theorem outputBufferCell_dk_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NN : ℤ) * 16384)
    (hh : 0 ≤ h ∧ h < (sz.Hk : ℤ))
    (hb : 0 ≤ b ∧ b < (sz.B : ℤ)) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 1088 .w64 + (h * signedBits .w64 (paramInt L 1112 .w64) +
        b * signedBits .w64 (paramInt L 1120 .w64) + lin) * 4) .w32 := by
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), Or.inl ?_⟩
  refine ⟨"epilogue.mdKaccum", rfl, paramInt L 1088 .w64, .float .fp32, dk_accum_srcVar F, rfl,
    _, dk_accum_buffer_dims F, [lin, h, b],
    List.Forall₂.cons ⟨hlin.1, by omega⟩
      (List.Forall₂.cons ⟨hh.1, hh.2⟩
      (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
  simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
  ring

private theorem outputBufferCell_dv_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NN : ℤ) * 16384)
    (hh : 0 ≤ h ∧ h < (sz.Hk : ℤ))
    (hb : 0 ≤ b ∧ b < (sz.B : ℤ)) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 1128 .w64 + (h * signedBits .w64 (paramInt L 1152 .w64) +
        b * signedBits .w64 (paramInt L 1160 .w64) + lin) * 4) .w32 := by
  dsimp only [OutputBufferCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), Or.inl ?_⟩
  refine ⟨"epilogue.mdVaccum", rfl, paramInt L 1128 .w64, .float .fp32, dv_accum_srcVar F, rfl,
    _, dv_accum_buffer_dims F, [lin, h, b],
    List.Forall₂.cons ⟨hlin.1, by omega⟩
      (List.Forall₂.cons ⟨hh.1, hh.2⟩
      (List.Forall₂.cons ⟨hb.1, hb.2⟩ List.Forall₂.nil)), ?_⟩
  simp only [List.zipWith, List.sum_cons, List.sum_nil, Width.bytes, mul_one, add_zero]
  ring

private theorem outputBufferCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hobp : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {p : ℤ} {w : Width}
    (hbc : OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w) :
    0 ≤ p ∧ p + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hbc with ⟨layout, hlay, view, hv, hcell⟩
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ((hobp layout hlay k layout.outputs[k] (List.getElem?_eq_getElem hk_lt)).1 p w hcell).1

/-- Global write predicate: every global store targets a 32-bit `dQaccum`/`dKaccum`/`dVaccum`
output buffer cell for all valid spec inputs. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  w = .w32 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (a : ℤ) .w32

/-! ## 4. Symbolic Term Evaluation Lemmas (LPT Scheduler, Causal `mMin`, Accumulator Addresses) -/

private structure LptEnvVals (L : Launch 𝕜) (sz : Sizes) (F : ConcretePreFacts L sz)
    (env : Var → Option ℤ) (cx : ℤ) : Prop where
  hp0    : env (.param 0 .w32)    = some (paramInt L 0 .w32)
  hp16   : env (.param 16 .w32)   = some (paramInt L 16 .w32)
  hp64   : env (.param 64 .w64)   = some (paramInt L 64 .w64)
  hp88   : env (.param 88 .w64)   = some (paramInt L 88 .w64)
  hp96   : env (.param 96 .w64)   = some (paramInt L 96 .w64)
  hp972  : env (.param 972 .w32)  = some 0
  hp1088 : env (.param 1088 .w64) = some (paramInt L 1088 .w64)
  hp1112 : env (.param 1112 .w64) = some (paramInt L 1112 .w64)
  hp1120 : env (.param 1120 .w64) = some (paramInt L 1120 .w64)
  hp1128 : env (.param 1128 .w64) = some (paramInt L 1128 .w64)
  hp1152 : env (.param 1152 .w64) = some (paramInt L 1152 .w64)
  hp1160 : env (.param 1160 .w64) = some (paramInt L 1160 .w64)
  hp1168 : env (.param 1168 .w32) = some (sz.G : ℤ)
  hp1172 : env (.param 1172 .w32) = some (paramInt L 1172 .w32)
  hp1176 : env (.param 1176 .w32) = some (paramInt L 1176 .w32)
  hp1280 : env (.param 1280 .w32) = some ((sz.Hk * sz.G : ℕ) : ℤ)
  hp1284 : env (.param 1284 .w32) = some (paramInt L 1284 .w32)
  hp1288 : env (.param 1288 .w32) = some (paramInt L 1288 .w32)
  hp1292 : env (.param 1292 .w32) = some (paramInt L 1292 .w32)
  hp1296 : env (.param 1296 .w32) = some (paramInt L 1296 .w32)
  hp1300 : env (.param 1300 .w32) = some (paramInt L 1300 .w32)
  hp1304 : env (.param 1304 .w32) = some (paramInt L 1304 .w32)
  hp1308 : env (.param 1308 .w32) = some (paramInt L 1308 .w32)
  hp1312 : env (.param 1312 .w32) = some (paramInt L 1312 .w32)
  hp1316 : env (.param 1316 .w32) = some (paramInt L 1316 .w32)
  hp1320 : env (.param 1320 .w32) = some (paramInt L 1320 .w32)
  hp1324 : env (.param 1324 .w32) = some (paramInt L 1324 .w32)
  hp1328 : env (.param 1328 .w32) = some (paramInt L 1328 .w32)
  hcx    : env (.sreg .ctaidX)    = some cx
  hcx_r  : 0 ≤ cx ∧ cx < (sz.NN : ℤ) * ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)
  hcx_31 : cx < 2 ^ 31
  hG_pos : 0 < sz.G
  hNN_pos : 0 < sz.NN
  hHB_31 : ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) < 2 ^ 31

private theorem eval_isFastDiv {env : Var → Option ℤ}
    {pDiv pMul pSh : Nat} {isNum : SymTerm → Bool} {d m s n : ℤ}
    (hpD : env (.param pDiv .w32) = some d)
    (hpM : env (.param pMul .w32) = some m)
    (hpS : env (.param pSh .w32) = some s)
    (hd_pos : 0 < d) (hd_lt31 : d < 2 ^ 31)
    (hm_r : 0 ≤ m ∧ m < 2 ^ 32)
    (hs_nn : 0 ≤ s) (hs_le : 1 < d → s ≤ 32)
    (hn_r : 0 ≤ n ∧ n < 2 ^ 31)
    (hNum : ∀ u, isNum u = true → u.eval env = some n)
    (hfd : ∀ x : ℤ, 0 ≤ x → x < 2 ^ 31 → 0 < d →
      (if d = 1 then x else (x * m / 2 ^ 32) / 2 ^ s.toNat) = x / d)
    {t : SymTerm} (ht : isFastDiv pDiv pMul pSh isNum t = true) :
    t.eval env = some (n / d) := by
  unfold isFastDiv at ht; split at ht
  · next pd n1 n2 pm ps =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at ht
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hn1⟩, hn2⟩ := ht
    have he1 := hNum n1 hn1
    have he2 := hNum n2 hn2
    have hq := hfd n hn_r.1 hn_r.2 hd_pos
    by_cases hd1 : d = 1
    · simp only [SymTerm.eval, hpD, hpM, hpS, he1, he2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq, hd1,
        toSigned_w32_eq (x := 1) (by omega) (by omega), decide_true]
      rw [Int.ediv_one]
    · simp only [hd1, ite_false] at hq
      have hs32 : s ≤ 32 := hs_le (by omega)
      have hmin : min s.toNat Width.w32.bits = s.toNat := by simp [Width.bits]; omega
      have hmul_lo : 0 ≤ n * m / 2 ^ 32 := Int.ediv_nonneg (Int.mul_nonneg hn_r.1 hm_r.1) (by norm_num)
      have hmul_hi : n * m / 2 ^ 32 < 2 ^ 32 := by
        have hlt : n * m < 2 ^ 32 * 2 ^ 32 := by nlinarith
        exact Int.ediv_lt_of_lt_mul (by norm_num) hlt
      have hdiv_lo : 0 ≤ (n * m / 2 ^ 32) / 2 ^ s.toNat := Int.ediv_nonneg hmul_lo (by positivity)
      have hdiv_hi : (n * m / 2 ^ 32) / 2 ^ s.toNat < 2 ^ 32 := by
        have : (n * m / 2 ^ 32) / 2 ^ s.toNat ≤ n * m / 2 ^ 32 := Int.ediv_le_self _ (by positivity)
        omega
      have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
      simp only [SymTerm.eval, hpD, hpM, hpS, he1, he2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32,
        toSigned_w32_eq (x := d) (by omega) hd_lt31,
        toSigned_w32_eq (x := 1) (by omega) (by omega),
        hd1, decide_false,
        Int.emod_eq_of_lt hmul_lo hmul_hi, hmin,
        Int.emod_eq_of_lt hdiv_lo hdiv_hi, hq]
      simp only [show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.emod_eq_of_lt (hq ▸ hdiv_lo) (hq ▸ hdiv_hi)]
  · cases ht

private theorem eval_lpt_decoded {L : Launch 𝕜} {sz : Sizes} {F : ConcretePreFacts L sz}
    {env : Var → Option ℤ} {cx : ℤ} (E : LptEnvVals L sz F env cx) :
    let sec := cx / paramInt L 1304 .w32
    let rem := cx % paramInt L 1304 .w32
    let d   := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
    let nb  := rem / d
    let bh  := sec * paramInt L 1292 .w32 + rem % d
    let bb  := bh / ((sz.Hk * sz.G : ℕ) : ℤ)
    let bhH := bh % ((sz.Hk * sz.G : ℕ) : ℤ)
    let mMin := max 0 ((paramInt L 0 .w32 + 128 * nb - paramInt L 16 .w32) / 64)
    (0 ≤ nb ∧ nb < sz.NN) ∧ (0 ≤ bb ∧ bb < sz.B) ∧ (0 ≤ bhH ∧ bhH < ((sz.Hk * sz.G : ℕ) : ℤ)) ∧
    (0 ≤ mMin ∧ mMin ≤ 32768) ∧
    (∀ t, isNBlock t = true → t.eval env = some nb) ∧
    (∀ t, isBidB t = true → t.eval env = some bb) ∧
    (∀ t, isBidH t = true → t.eval env = some bhH) ∧
    (∀ t, isHeadK t = true → t.eval env = some (bhH / (sz.G : ℤ))) ∧
    (∀ t, isNmTerm t = true → t.eval env = some (sz.NM : ℤ)) ∧
    (∀ t, isMMin t = true → t.eval env = some mMin) := by
  intro sec rem d nb bh bb bhH mMin
  have hH_pos : 0 < ((sz.Hk * sz.G : ℕ) : ℤ) := by
    have : 0 < sz.Hk * sz.G := Nat.mul_pos F.hHk_pos E.hG_pos; exact_mod_cast this
  have hlb := lpt_scheduler_bounds (B := (sz.B : ℤ)) (H := ((sz.Hk * sz.G : ℕ) : ℤ)) (NN := (sz.NN : ℤ))
    (L2m := paramInt L 1292 .w32) (L2M := paramInt L 1304 .w32) (q := paramInt L 1328 .w32)
    (L2r := paramInt L 1316 .w32) (x := cx)
    (by exact_mod_cast F.hB_pos) hH_pos (by exact_mod_cast E.hNN_pos)
    F.hp1292_pos F.hp1304_eq F.hp1328_eq F.hp1316_eq E.hcx_r.1 E.hcx_r.2
  change 0 ≤ sec ∧ sec ≤ paramInt L 1328 .w32 ∧ 0 ≤ rem ∧ rem < paramInt L 1304 .w32 ∧
    1 ≤ d ∧ d ≤ paramInt L 1292 .w32 ∧ 0 ≤ nb ∧ nb < (sz.NN : ℤ) ∧
    0 ≤ bh ∧ bh < ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) ∧
    0 ≤ bb ∧ bb < (sz.B : ℤ) ∧ 0 ≤ bhH ∧ bhH < ((sz.Hk * sz.G : ℕ) : ℤ) at hlb
  rcases hlb with ⟨hsec_nn, hsec_le, hrem_nn, hrem_lt, hd_lo, hd_hi, hnb_nn, hnb_lt,
    hbh_nn, hbh_lt, hbb_nn, hbb_lt, hbhH_nn, hbhH_lt⟩
  have hcx_31 := E.hcx_31
  have hHB_31 := E.hHB_31
  have hp1292_pos := F.hp1292_pos
  have hp1292_lt31 := F.hp1292_lt31
  have hp1304_lt31 := F.hp1304_lt31
  have hp1316_lt31 := F.hp1316_lt31
  have hL2M_pos : 0 < paramInt L 1304 .w32 := by rw [F.hp1304_eq]; nlinarith [E.hNN_pos, F.hp1292_pos]
  have hq_nn : 0 ≤ paramInt L 1328 .w32 := by rw [F.hp1328_eq]; exact Int.ediv_nonneg (by nlinarith) (by omega)
  have hq_lt31 : paramInt L 1328 .w32 < 2 ^ 31 := by
    rw [F.hp1328_eq]
    have : (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) / paramInt L 1292 .w32 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ) :=
      Int.ediv_le_self (paramInt L 1292 .w32) (by nlinarith)
    have := E.hHB_31; omega
  have hp1316_pos : 0 < paramInt L 1316 .w32 := by
    rw [F.hp1316_eq]; split_ifs with h0
    · omega
    · have := Int.emod_nonneg (((sz.Hk * sz.G : ℕ) : ℤ) * (sz.B : ℤ)) (by omega : paramInt L 1292 .w32 ≠ 0)
      omega
  have hEvGrp : ∀ t, isGrpIdx t = true → t.eval env = some sec := fun t ht =>
    eval_isFastDiv E.hp1304 E.hp1308 E.hp1312 hL2M_pos F.hp1304_lt31 F.hp1308_rng F.hp1312_rng.1
      F.hfd_l2M_s ⟨E.hcx_r.1, E.hcx_31⟩ (fun u hu => by unfold isCtaidX at hu; split at hu; exact E.hcx; cases hu)
      F.hfd_l2M ht
  have hEvRem : ∀ t, isGrpRem t = true → t.eval env = some rem := by
    intro t ht; unfold isGrpRem at ht; split at ht
    · next g =>
      have hg := hEvGrp g ht
      have hprod_nn : 0 ≤ paramInt L 1304 .w32 * sec := mul_nonneg (by omega) hsec_nn
      have hprod_le : paramInt L 1304 .w32 * sec ≤ cx := by
        have hdm := Int.mul_ediv_add_emod cx (paramInt L 1304 .w32)
        change paramInt L 1304 .w32 * sec + rem = cx at hdm; omega
      simp only [SymTerm.eval, E.hcx, E.hp1304, hg, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq E.hcx_r.1 E.hcx_31,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1304 .w32) F.hp1304_lt31,
        toSigned_w32_eq hsec_nn (by omega)]
      have hm : (paramInt L 1304 .w32 * sec) % 2 ^ Width.w32.bits = paramInt L 1304 .w32 * sec :=
        Int.emod_eq_of_lt hprod_nn (by simp [Width.bits]; omega)
      rw [hm, toSigned_w32_eq hprod_nn (by omega)]
      have hsub : cx - paramInt L 1304 .w32 * sec = rem := by
        have hdm := Int.mul_ediv_add_emod cx (paramInt L 1304 .w32)
        change paramInt L 1304 .w32 * sec + rem = cx at hdm; omega
      rw [hsub]; congr 1; exact Int.emod_eq_of_lt hrem_nn (by simp [Width.bits]; omega)
    · cases ht
  have hEvPred : ∀ t, isFullGrpPred t = true → t.eval env = some (if sec < paramInt L 1328 .w32 then 1 else 0) := by
    intro t ht; unfold isFullGrpPred at ht; split at ht
    · next g =>
      have hg := hEvGrp g ht
      simp only [SymTerm.eval, hg, E.hp1328, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, Cmp.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq hsec_nn (by omega), toSigned_w32_eq hq_nn hq_lt31]
      by_cases hlt : sec < paramInt L 1328 .w32 <;> simp [hlt]
    · cases ht
  have hEvQF : ∀ t, isQFull t = true → t.eval env = some (rem / paramInt L 1292 .w32) := fun t ht =>
    eval_isFastDiv E.hp1292 E.hp1296 E.hp1300 (by omega) F.hp1292_lt31 F.hp1296_rng F.hp1300_rng.1
      F.hfd_l2m_s ⟨hrem_nn, by omega⟩ hEvRem F.hfd_l2m ht
  have hEvQR : ∀ t, isQRem t = true → t.eval env = some (rem / paramInt L 1316 .w32) := fun t ht =>
    eval_isFastDiv E.hp1316 E.hp1320 E.hp1324 hp1316_pos F.hp1316_lt31 F.hp1320_rng F.hp1324_rng.1
      F.hfd_l2r_s ⟨hrem_nn, by omega⟩ hEvRem F.hfd_l2r ht
  have hEvNB : ∀ t, isNBlock t = true → t.eval env = some nb := by
    intro t ht; unfold isNBlock at ht; split at ht
    · next p qf qr =>
      simp only [Bool.and_eq_true] at ht
      have hp := hEvPred p ht.1.1; have hqf := hEvQF qf ht.1.2; have hqr := hEvQR qr ht.2
      simp only [SymTerm.eval, hp, hqf, hqr, Option.bind_eq_bind, Option.bind_some, Fn3.eval]
      by_cases hlt : sec < paramInt L 1328 .w32 <;> simp [hlt, nb, d]
    · cases ht
  have hEvBhIn : ∀ t, isBhInGrp t = true → t.eval env = some (rem % d) := by
    intro t ht; unfold isBhInGrp at ht; split at ht
    · next rT p qf qr =>
      simp only [Bool.and_eq_true] at ht
      have hr := hEvRem rT ht.1.1.1; have hp := hEvPred p ht.1.1.2
      have hqf := hEvQF qf ht.1.2; have hqr := hEvQR qr ht.2
      have hqf_nn : 0 ≤ rem / paramInt L 1292 .w32 := Int.ediv_nonneg hrem_nn (by omega)
      have hqf_le : paramInt L 1292 .w32 * (rem / paramInt L 1292 .w32) ≤ rem := by
        have := Int.mul_ediv_add_emod rem (paramInt L 1292 .w32)
        have := Int.emod_nonneg rem (by omega : paramInt L 1292 .w32 ≠ 0); omega
      have hqr_nn : 0 ≤ rem / paramInt L 1316 .w32 := Int.ediv_nonneg hrem_nn (by omega)
      have hqr_le : paramInt L 1316 .w32 * (rem / paramInt L 1316 .w32) ≤ rem := by
        have := Int.mul_ediv_add_emod rem (paramInt L 1316 .w32)
        have := Int.emod_nonneg rem (by omega : paramInt L 1316 .w32 ≠ 0); omega
      simp only [SymTerm.eval, hr, hp, hqf, hqr, E.hp1292, E.hp1316, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq hrem_nn (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1292 .w32) F.hp1292_lt31,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1316 .w32) F.hp1316_lt31,
        toSigned_w32_eq hqf_nn (by have := Int.ediv_le_self (paramInt L 1292 .w32) hrem_nn; omega),
        toSigned_w32_eq hqr_nn (by have := Int.ediv_le_self (paramInt L 1316 .w32) hrem_nn; omega)]
      have hmf : (paramInt L 1292 .w32 * (rem / paramInt L 1292 .w32)) % 2 ^ Width.w32.bits =
          paramInt L 1292 .w32 * (rem / paramInt L 1292 .w32) :=
        Int.emod_eq_of_lt (mul_nonneg (by omega) hqf_nn) (by simp [Width.bits]; omega)
      have hmr : (paramInt L 1316 .w32 * (rem / paramInt L 1316 .w32)) % 2 ^ Width.w32.bits =
          paramInt L 1316 .w32 * (rem / paramInt L 1316 .w32) :=
        Int.emod_eq_of_lt (mul_nonneg (by omega) hqr_nn) (by simp [Width.bits]; omega)
      rw [hmf, hmr]
      by_cases hlt : sec < paramInt L 1328 .w32
      · have hqf_m0 : 0 ≤ paramInt L 1292 .w32 * (rem / paramInt L 1292 .w32) := mul_nonneg (by omega) hqf_nn
        simp only [hlt, ite_true, Option.bind_some, toSigned_w32_eq hqf_m0 (by omega), d]
        have hsub : rem - paramInt L 1292 .w32 * (rem / paramInt L 1292 .w32) = rem % paramInt L 1292 .w32 := by
          have := Int.mul_ediv_add_emod rem (paramInt L 1292 .w32); omega
        rw [hsub]; congr 1
        exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega))
          (by have := Int.emod_lt_of_pos rem (by omega : 0 < paramInt L 1292 .w32); simp only [Width.bits]; omega)
      · have hqr_m0 : 0 ≤ paramInt L 1316 .w32 * (rem / paramInt L 1316 .w32) := mul_nonneg (by omega) hqr_nn
        simp only [hlt, ite_false, show (0 : ℤ) ≠ 1 by decide, Option.bind_some,
          toSigned_w32_eq hqr_m0 (by omega), d]
        have hsub : rem - paramInt L 1316 .w32 * (rem / paramInt L 1316 .w32) = rem % paramInt L 1316 .w32 := by
          have := Int.mul_ediv_add_emod rem (paramInt L 1316 .w32); omega
        rw [hsub]; congr 1
        exact Int.emod_eq_of_lt (Int.emod_nonneg _ (by omega))
          (by have := Int.emod_lt_of_pos rem hp1316_pos; simp [Width.bits]; omega)
    · cases ht
  have hEvBh : ∀ t, isBh t = true → t.eval env = some bh := by
    intro t ht; unfold isBh at ht; split at ht
    · next g bhg =>
      simp only [Bool.and_eq_true] at ht
      have hg := hEvGrp g ht.1; have hbg := hEvBhIn bhg ht.2
      have hrm_nn : 0 ≤ rem % d := Int.emod_nonneg _ (by omega)
      have hrm_lt : rem % d < d := Int.emod_lt_of_pos _ (by omega)
      have hbh_lt31 : bh < 2 ^ 31 := by have := E.hHB_31; omega
      simp only [SymTerm.eval, E.hp1292, hg, hbg, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn3.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 1292 .w32) F.hp1292_lt31,
        toSigned_w32_eq hsec_nn (by omega), toSigned_w32_eq hrm_nn (by omega)]
      congr 1
      rw [show paramInt L 1292 .w32 * sec + rem % d = bh by dsimp only [bh]; ring]
      exact Int.emod_eq_of_lt hbh_nn (by simp [Width.bits]; omega)
    · cases ht
  have hEvBB : ∀ t, isBidB t = true → t.eval env = some bb := fun t ht =>
    eval_isFastDiv E.hp1280 E.hp1284 E.hp1288 hH_pos F.hH_lt31 F.hp1284_rng F.hp1288_rng.1
      F.hfd_head_s ⟨hbh_nn, by have := E.hHB_31; omega⟩ hEvBh F.hfd_head ht
  have hEvBH : ∀ t, isBidH t = true → t.eval env = some bhH := by
    intro t ht; unfold isBidH at ht; split at ht
    · next bhT bbT =>
      simp only [Bool.and_eq_true] at ht
      have hbhT := hEvBh bhT ht.1; have hbbT := hEvBB bbT ht.2
      have hprod_nn : 0 ≤ ((sz.Hk * sz.G : ℕ) : ℤ) * bb := mul_nonneg (by omega) hbb_nn
      have hprod_le : ((sz.Hk * sz.G : ℕ) : ℤ) * bb ≤ bh := by
        have hdm := Int.mul_ediv_add_emod bh ((sz.Hk * sz.G : ℕ) : ℤ)
        change ((sz.Hk * sz.G : ℕ) : ℤ) * bb + bhH = bh at hdm; omega
      simp only [SymTerm.eval, hbhT, E.hp1280, hbbT, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq hbh_nn (by have := E.hHB_31; omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((sz.Hk * sz.G : ℕ) : ℤ)) F.hH_lt31,
        toSigned_w32_eq hbb_nn (by have := F.hB_lt31; omega)]
      have hm : (((sz.Hk * sz.G : ℕ) : ℤ) * bb) % 2 ^ Width.w32.bits = ((sz.Hk * sz.G : ℕ) : ℤ) * bb :=
        Int.emod_eq_of_lt hprod_nn (by have := E.hHB_31; simp only [Width.bits]; omega)
      rw [hm, toSigned_w32_eq hprod_nn (by have := E.hHB_31; omega)]
      have hsub : bh - ((sz.Hk * sz.G : ℕ) : ℤ) * bb = bhH := by
        have hdm := Int.mul_ediv_add_emod bh ((sz.Hk * sz.G : ℕ) : ℤ)
        change ((sz.Hk * sz.G : ℕ) : ℤ) * bb + bhH = bh at hdm; omega
      rw [hsub]; congr 1
      exact Int.emod_eq_of_lt hbhH_nn (by have := F.hH_lt31; simp [Width.bits]; omega)
    · cases ht
  have hEvHK : ∀ t, isHeadK t = true → t.eval env = some (bhH / (sz.G : ℤ)) := fun t ht =>
    eval_isFastDiv E.hp1168 E.hp1172 E.hp1176 (by exact_mod_cast E.hG_pos) F.hG_lt31 F.hp1172_rng F.hp1176_rng.1
      F.hfd_ep_s ⟨hbhH_nn, by have := F.hH_lt31; omega⟩ hEvBH F.hfd_ep ht
  have hEvNM : ∀ t, isNmTerm t = true → t.eval env = some (sz.NM : ℤ) := by
    intro t ht; unfold isNmTerm isDiv64 at ht; split at ht
    · next a1 a2 =>
      simp only [Bool.and_eq_true] at ht
      have harg : ∀ u, isNmArg u = true → u.eval env = some (paramInt L 0 .w32 + 63) := by
        intro u hu; unfold isNmArg at hu; split at hu
        · have := F.hseqq_pos; have := F.hseqq_le
          simp only [SymTerm.eval, E.hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some,
            Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 0 .w32) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 63) (by omega)]
          congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · cases hu
      have ha1 := harg a1 ht.1; have ha2 := harg a2 ht.2
      have h0 := F.hseqq_pos; have hle := F.hseqq_le; have hnm := F.hNM_eq
      have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
      have hsh26 : (2 : ℤ) ^ min (Int.toNat 26) Width.w32.bits = 2 ^ 26 := by decide
      have hsh6  : (2 : ℤ) ^ min (Int.toNat 6)  Width.w32.bits = 64     := by decide
      have hw32  : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
      have hdiv31 : (paramInt L 0 .w32 + 63) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      simp only [SymTerm.eval, ha1, ha2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh31, hsh26, hsh6,
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 0 .w32 + 63) (by omega), hdiv31]
      simp only [Int.zero_emod, Int.zero_ediv, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega), add_zero]
      rw [toSigned_w32_of_mod (by omega : -(2 ^ 31 : ℤ) ≤ paramInt L 0 .w32 + 63) (by omega), ← hnm]; congr 1; exact Int.emod_eq_of_lt (by omega) (by omega)
    · cases ht
  have hnb_le8192 : nb < 8192 := by have := F.hNN_eq; have := F.hp16_eq; have := F.hseqk_le; omega
  have hmMin_rng : 0 ≤ mMin ∧ mMin ≤ 32768 := by
    have := F.hseqq_pos; have := F.hseqq_le; have := F.hp16_eq; have := F.hseqk_pos; have := F.hseqk_le
    dsimp only [mMin]; omega
  have hEvMMin : ∀ t, isMMin t = true → t.eval env = some mMin := by
    intro t ht; unfold isMMin at ht; split at ht
    · next dT =>
      unfold isDiv64 at ht; split at ht
      · next a1 a2 =>
        simp only [Bool.and_eq_true] at ht
        set v : ℤ := paramInt L 0 .w32 + 128 * nb - paramInt L 16 .w32
        have hv_rng : -(2 ^ 21 : ℤ) ≤ v ∧ v < 2 ^ 22 := by
          have := F.hseqq_pos; have := F.hseqq_le; have := F.hp16_eq; have := F.hseqk_pos; have := F.hseqk_le; omega
        have harg : ∀ u, isMMinArg u = true → u.eval env = some (v % 2 ^ 32) := by
          intro u hu; unfold isMMinArg at hu; split at hu
          · next nbT =>
            have hnb := hEvNB nbT hu
            have hsh7 : (2 : ℤ) ^ min (Int.toNat 7) Width.w32.bits = 128 := by decide
            have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
            have h0 := F.hseqq_pos; have hle := F.hseqq_le; have hp16 := F.hp16_eq; have hk0 := F.hseqk_pos; have hkle := F.hseqk_le
            simp only [SymTerm.eval, E.hp0, E.hp16, E.hp972, hnb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, hw32, hsh7,
              Int.emod_eq_of_lt (by omega : 0 ≤ nb * 128) (by omega : nb * 128 < 2 ^ 32),
              toSigned_w32_eq (by omega : 0 ≤ paramInt L 0 .w32) (by omega),
              toSigned_w32_eq (by omega : 0 ≤ nb * 128) (by omega),
              toSigned_w32_eq (by omega : 0 ≤ paramInt L 16 .w32) (by omega),
              toSigned_w32_eq (by omega : 0 ≤ (0 : ℤ)) (by omega)]
            have ha : (paramInt L 0 .w32 + nb * 128) % 2 ^ 32 = paramInt L 0 .w32 + 128 * nb := by
              rw [show paramInt L 0 .w32 + nb * 128 = paramInt L 0 .w32 + 128 * nb by ring]
              exact Int.emod_eq_of_lt (by omega) (by omega)
            rw [ha, toSigned_w32_eq (by omega : 0 ≤ paramInt L 0 .w32 + 128 * nb) (by omega)]
            rw [show paramInt L 0 .w32 + 128 * nb - paramInt L 16 .w32 = v from rfl]
            rw [toSigned_w32_of_mod (by omega) (by omega), sub_zero]
          · cases hu
        have ha1 := harg a1 ht.1; have ha2 := harg a2 ht.2
        have hsh31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
        have hsh26 : (2 : ℤ) ^ min (Int.toNat 26) Width.w32.bits = 2 ^ 26 := by decide
        have hsh6  : (2 : ℤ) ^ min (Int.toNat 6)  Width.w32.bits = 64     := by decide
        have hw32  : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
        simp only [SymTerm.eval, ha1, ha2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq, hw32, hsh31, hsh26, hsh6,
          toSigned_w32_of_mod (by omega : -(2 ^ 31 : ℤ) ≤ v) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega)]
        by_cases hv0 : 0 ≤ v
        · have hd31 : v / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt hv0 (by omega)
          rw [hd31]
          simp only [Int.zero_emod, Int.zero_ediv, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega), add_zero]
          rw [toSigned_w32_of_mod (by omega : -(2 ^ 31 : ℤ) ≤ v) (by omega)]
          rw [toSigned_w32_of_mod (by omega : -(2 ^ 31 : ℤ) ≤ v / 64) (by omega)]
          have hmx : max (v / 64) 0 = mMin := by dsimp only [mMin, v]; omega
          rw [hmx]; congr 1; exact Int.emod_eq_of_lt hmMin_rng.1 (by omega)
        · have hd31 : v / 2 ^ 31 = -1 := by omega
          rw [hd31]
          have hm1 : (-1 : ℤ) % 2 ^ 32 = 4294967295 := by decide
          have hd26 : (4294967295 : ℤ) / 2 ^ 26 = 63 := by decide
          have hm63 : (63 : ℤ) % 2 ^ 32 = 63 := by decide
          rw [hm1, hd26, hm63, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 63) (by omega)]
          rw [toSigned_w32_of_mod (by omega : -(2 ^ 31 : ℤ) ≤ v + 63) (by omega)]
          have hq_le : (v + 63) / 64 ≤ 0 := by omega
          rw [toSigned_w32_of_mod (by omega : -(2 ^ 31 : ℤ) ≤ (v + 63) / 64) (by omega)]
          have hmx : max ((v + 63) / 64) 0 = 0 := max_eq_right hq_le
          have hm0 : mMin = 0 := by dsimp only [mMin, v]; omega
          rw [hmx, hm0]; rfl
      · cases ht
    · cases ht
  exact ⟨⟨hnb_nn, hnb_lt⟩, ⟨hbb_nn, hbb_lt⟩, ⟨hbhH_nn, hbhH_lt⟩, hmMin_rng,
    hEvNB, hEvBB, hEvBH, hEvHK, hEvNM, hEvMMin⟩

private theorem eval_isHbBH {env : Var → Option ℤ} {p88 p96 bb bh : ℤ}
    (hp88 : env (.param 88 .w64) = some p88) (hp96 : env (.param 96 .w64) = some p96)
    (hbb : ∀ t, isBidB t = true → t.eval env = some bb)
    (hbh : ∀ t, isBidH t = true → t.eval env = some bh)
    (hbb_r : 0 ≤ bb ∧ bb < 2 ^ 31) (hbh_r : 0 ≤ bh ∧ bh < 2 ^ 31)
    {t : SymTerm} (ht : isHbBH t = true) :
    t.eval env = some ((bb * p96 + bh * p88) % 2 ^ 64) := by
  unfold isHbBH at ht; split at ht
  · next bbT bhT =>
    simp only [Bool.and_eq_true] at ht
    have h1 := hbb bbT ht.1; have h2 := hbh bhT ht.2
    simp only [SymTerm.eval, hp88, hp96, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt hbb_r.1 (by simp [Width.bits]; omega : bb < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt hbh_r.1 (by simp [Width.bits]; omega : bh < 2 ^ Width.w32.bits),
      toSigned_w32_eq hbb_r.1 hbb_r.2, toSigned_w32_eq hbh_r.1 hbh_r.2]
    congr 1
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hbb64 : bb % 2 ^ 64 = bb := Int.emod_eq_of_lt hbb_r.1 (by omega)
    have hbh64 : bh % 2 ^ 64 = bh := Int.emod_eq_of_lt hbh_r.1 (by omega)
    simp only [hw64, hbb64, hbh64]
    exact mul_add_mod64_signed p96 bb p88 bh
  · cases ht

private theorem eval_isHbHB {env : Var → Option ℤ} {p88 p96 bb bh : ℤ}
    (hp88 : env (.param 88 .w64) = some p88) (hp96 : env (.param 96 .w64) = some p96)
    (hbb : ∀ t, isBidB t = true → t.eval env = some bb)
    (hbh : ∀ t, isBidH t = true → t.eval env = some bh)
    (hbb_r : 0 ≤ bb ∧ bb < 2 ^ 31) (hbh_r : 0 ≤ bh ∧ bh < 2 ^ 31)
    {t : SymTerm} (ht : isHbHB t = true) :
    t.eval env = some ((bb * p96 + bh * p88) % 2 ^ 64) := by
  unfold isHbHB at ht; split at ht
  · next bhT bbT =>
    simp only [Bool.and_eq_true] at ht
    have h1 := hbh bhT ht.1; have h2 := hbb bbT ht.2
    simp only [SymTerm.eval, hp88, hp96, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt hbb_r.1 (by simp [Width.bits]; omega : bb < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt hbh_r.1 (by simp [Width.bits]; omega : bh < 2 ^ Width.w32.bits),
      toSigned_w32_eq hbb_r.1 hbb_r.2, toSigned_w32_eq hbh_r.1 hbh_r.2]
    congr 1
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hbb64 : bb % 2 ^ 64 = bb := Int.emod_eq_of_lt hbb_r.1 (by omega)
    have hbh64 : bh % 2 ^ 64 = bh := Int.emod_eq_of_lt hbh_r.1 (by omega)
    simp only [hw64, hbb64, hbh64]
    rw [mul_add_mod64_signed]; congr 1; ring
  · cases ht

private theorem eval_isMStart {env : Var → Option ℤ} {nm mm : ℤ}
    (hnm : ∀ t, isNmTerm t = true → t.eval env = some nm)
    (hmm : ∀ t, isMMin t = true → t.eval env = some mm)
    (hnm_r : 0 ≤ nm ∧ nm ≤ 16384) (hmm_r : 0 ≤ mm ∧ mm < nm)
    {t : SymTerm} (ht : isMStart t = true) :
    t.eval env = some (mm + (nm - mm) % 2) := by
  unfold isMStart at ht; split at ht
  · next nmT mm1 mm2 mm3 =>
    simp only [Bool.and_eq_true] at ht
    have h0 := hnm nmT ht.1.1.1; have h1 := hmm mm1 ht.1.1.2
    have h2 := hmm mm2 ht.1.2; have h3 := hmm mm3 ht.2
    have hsub_m : (nm - mm) % 2 ^ Width.w32.bits = nm - mm :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hmod_m : ((nm - mm) % 2) % 2 ^ Width.w32.bits = (nm - mm) % 2 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hm1_m : (mm + 1) % 2 ^ Width.w32.bits = mm + 1 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    simp only [SymTerm.eval, h0, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, Fn3.eval, ITy.read, ↓reduceIte, reduceCtorEq,
      toSigned_w32_eq hnm_r.1 (by omega), toSigned_w32_eq hmm_r.1 (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega),
      hsub_m, bitsOf_w32_and_one (by omega : 0 ≤ nm - mm) (by omega), hmod_m, hm1_m]
    by_cases hodd : (nm - mm) % 2 = 1
    · simp [hodd]
    · have hev : (nm - mm) % 2 = 0 := by omega
      simp [hev]
  · cases ht

private theorem eval_isMStartLin {env : Var → Option ℤ} {nm mm : ℤ}
    (hnm : ∀ t, isNmTerm t = true → t.eval env = some nm)
    (hmm : ∀ t, isMMin t = true → t.eval env = some mm)
    (hnm_r : 0 ≤ nm ∧ nm ≤ 16384) (hmm_r : 0 ≤ mm ∧ mm < nm)
    {t : SymTerm} (ht : isMStartLin t = true) :
    t.eval env = some ((mm + (nm - mm) % 2) * 8192) := by
  unfold isMStartLin at ht; split at ht
  · next ms =>
    have hms := eval_isMStart hnm hmm hnm_r hmm_r ht
    have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
    simp only [SymTerm.eval, hms, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, hsh13]
    congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · cases ht

private theorem eval_isNotNmLeMMin {env : Var → Option ℤ} {nm mm : ℤ}
    (hnm : ∀ t, isNmTerm t = true → t.eval env = some nm)
    (hmm : ∀ t, isMMin t = true → t.eval env = some mm)
    (hnm_r : 0 ≤ nm ∧ nm < 2 ^ 31) (hmm_r : 0 ≤ mm ∧ mm < 2 ^ 31)
    {t : SymTerm} (ht : isNotNmLeMMin t = true) (hhold : t.eval env ≠ some 0) :
    mm < nm := by
  unfold isNotNmLeMMin at ht; split at ht
  · next nmT mmT =>
    simp only [Bool.and_eq_true] at ht
    have h1 := hnm nmT ht.1; have h2 := hmm mmT ht.2
    have hev : (SymTerm.app1 .pnot (.app2 (.setp .le ⟨.s, .w32⟩) nmT mmT)).eval env =
        some (if nm ≤ mm then 0 else 1) := by
      simp only [SymTerm.eval, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn1.evalIn, Fn1.eval, Fn2.eval, Cmp.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq hnm_r.1 hnm_r.2, toSigned_w32_eq hmm_r.1 hmm_r.2]
      by_cases hle : nm ≤ mm <;> simp [hle]
    rw [hev] at hhold; split_ifs at hhold
    · exact absurd rfl hhold
    · omega
  · cases ht

private theorem eval_isNotNmEqMMin1 {env : Var → Option ℤ} {nm mm : ℤ}
    (hnm : ∀ t, isNmTerm t = true → t.eval env = some nm)
    (hmm : ∀ t, isMMin t = true → t.eval env = some mm)
    (hnm_r : 0 ≤ nm ∧ nm < 2 ^ 31) (hmm_r : 0 ≤ mm ∧ mm + 1 < 2 ^ 31)
    {t : SymTerm} (ht : isNotNmEqMMin1 t = true) (hhold : t.eval env ≠ some 0) :
    nm ≠ mm + 1 := by
  unfold isNotNmEqMMin1 at ht; split at ht
  · next nmT mmT =>
    simp only [Bool.and_eq_true] at ht
    have h1 := hnm nmT ht.1; have h2 := hmm mmT ht.2
    have hm1 : (mm + 1) % 2 ^ Width.w32.bits = mm + 1 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) nmT
        (.app2 (.ibin .add ⟨.s, .w32⟩) mmT (.const 1)))).eval env =
        some (if nm = mm + 1 then 0 else 1) := by
      simp only [SymTerm.eval, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, Cmp.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq hnm_r.1 hnm_r.2, toSigned_w32_eq hmm_r.1 (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega), hm1,
        toSigned_w32_eq (by omega : 0 ≤ mm + 1) hmm_r.2]
      by_cases heq : nm = mm + 1 <;> simp [heq]
    rw [hev] at hhold; split_ifs at hhold
    · exact absurd rfl hhold
    · assumption
  · cases ht

private theorem eval_isDkvAccumAddr {env : Var → Option ℤ}
    {pBase pHead pBatch : Nat} {bV hV btV hk nb bb : ℤ}
    (hpb : env (.param pBase .w64) = some bV)
    (hph : env (.param pHead .w64) = some hV)
    (hpbt : env (.param pBatch .w64) = some btV)
    (hhk : ∀ t, isHeadK t = true → t.eval env = some hk)
    (hnb : ∀ t, isNBlock t = true → t.eval env = some nb)
    (hbb : ∀ t, isBidB t = true → t.eval env = some bb)
    (hhk_r : 0 ≤ hk ∧ hk < 2 ^ 31) (hnb_r : 0 ≤ nb ∧ nb < 8192) (hbb_r : 0 ≤ bb ∧ bb < 2 ^ 31)
    {t : SymTerm} (ht : isDkvAccumAddr pBase pHead pBatch t = true) :
    t.eval env = some ((bV + (bb * btV + hk * hV + nb * 16384) * 4) % 2 ^ 64) := by
  unfold isDkvAccumAddr at ht; split at ht
  · next pb ph hkT nbT pbs bbT =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at ht
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩ := ht
    have ehk := hhk hkT h1; have enb := hnb nbT h2; have ebb := hbb bbT h3
    have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    have hsh14 : (2 : ℤ) ^ min (Int.toNat 14) Width.w32.bits = 16384 := by decide
    have hsh2  : (2 : ℤ) ^ min (Int.toNat 2)  Width.w64.bits = 4     := by decide
    simp only [SymTerm.eval, hpb, hph, hpbt, ehk, enb, ebb, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      hw32, hw64, hsh14, hsh2,
      Int.emod_eq_of_lt hhk_r.1 (by omega : hk < 2 ^ 32),
      Int.emod_eq_of_lt (by omega : 0 ≤ nb * 16384) (by omega : nb * 16384 < 2 ^ 32),
      Int.emod_eq_of_lt hbb_r.1 (by omega : bb < 2 ^ 32),
      toSigned_w32_eq hhk_r.1 hhk_r.2,
      toSigned_w32_eq (by omega : 0 ≤ nb * 16384) (by omega),
      toSigned_w32_eq hbb_r.1 hbb_r.2, Int.emod_emod]
    congr 1
    have hgoal : (bV + (hV * hk + nb * 16384 + btV * bb) * 4) % 2 ^ 64 =
        (bV + (bb * btV + hk * hV + nb * 16384) * 4) % 2 ^ 64 := by congr 1; ring
    rw [← hgoal]
    simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]
  · cases ht

private theorem dq_bulk_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {bh bb baseLin : ℤ}
    (hbh : 0 ≤ bh ∧ bh < ((sz₀.Hk * sz₀.G : ℕ) : ℤ))
    (hbb : 0 ≤ bb ∧ bb < (sz₀.B : ℤ))
    (hbase : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192)
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L 64 .w64 + (bb * paramInt L 96 .w64 + bh * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) :
    ∀ j < 4096, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 4096 := by exact_mod_cast hj
  refine ⟨rfl, fun sz' s' i' hpre' => ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hobp' : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz') params binding stateViews L M₀ :=
    hpre_all sz' s' i' hpre'
  have hNM_eq : sz'.NM = sz₀.NM := by have h1 := F'.hNM_eq; have h2 := F₀.hNM_eq; omega
  have hHq_eq : sz'.Hk * sz'.G = sz₀.Hk * sz₀.G := by
    have h1 := F'.hp1280_eq; have h2 := F₀.hp1280_eq; omega
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hbc0 := outputBufferCell_dq_accum F'
    (lin := baseLin) (h := bh) (b := bb)
    ⟨hbase.1, by omega⟩ ⟨hbh.1, by rw [hHq_eq]; exact hbh.2⟩ ⟨hbb.1, by omega⟩
  have hmem0 := outputBufferCell_inMem hobp' hbc0
  have hw4 : Width.w32.bytes = 4 := rfl
  rw [hw4] at hmem0 ⊢
  set pBase : ℤ := paramInt L 64 .w64 + (bh * signedBits .w64 (paramInt L 88 .w64) +
      bb * signedBits .w64 (paramInt L 96 .w64) + baseLin) * 4
  have hpZ_eq : pZ = pBase := by
    rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 64 .w64) (paramInt L 88 .w64) (paramInt L 96 .w64) bh bb baseLin]
    exact Int.emod_eq_of_lt hmem0.1 (by omega)
  have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
      paramInt L 64 .w64 + (bh * signedBits .w64 (paramInt L 88 .w64) +
        bb * signedBits .w64 (paramInt L 96 .w64) + (baseLin + (j : ℤ))) * 4 := by
    rw [hpZ_eq]; push_cast
    rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
  rw [haddr_eq]
  exact outputBufferCell_dq_accum F'
    (lin := baseLin + (j : ℤ)) (h := bh) (b := bb)
    ⟨by omega, by omega⟩ ⟨hbh.1, by rw [hHq_eq]; exact hbh.2⟩ ⟨hbb.1, by omega⟩

private theorem dkv_bulk_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    (isV : Bool)
    {nb hk bb : ℤ}
    (hG_pos : 0 < sz₀.G)
    (hnb : 0 ≤ nb ∧ nb < (sz₀.NN : ℤ))
    (hhk : 0 ≤ hk ∧ hk < (sz₀.Hk : ℤ))
    (hbb : 0 ≤ bb ∧ bb < (sz₀.B : ℤ))
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L (if isV then 1128 else 1088) .w64 +
      (bb * paramInt L (if isV then 1160 else 1120) .w64 +
       hk * paramInt L (if isV then 1152 else 1112) .w64 + nb * 16384) * 4) % 2 ^ 64) :
    ∀ j < 16384, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 16384 := by exact_mod_cast hj
  refine ⟨rfl, fun sz' s' i' hpre' => ?_⟩
  have F' := extract_pre_facts hC hpre'
  have hobp' : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz') params binding stateViews L M₀ :=
    hpre_all sz' s' i' hpre'
  have hNN_eq : sz'.NN = sz₀.NN := by
    have h1 := F'.hNN_eq; have h2 := F₀.hNN_eq; have h3 := F'.hp16_eq; have h4 := F₀.hp16_eq; omega
  have hG_eq : sz'.G = sz₀.G := by have h1 := F'.hp1168_eq; have h2 := F₀.hp1168_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by
    have hmul : sz'.Hk * sz₀.G = sz₀.Hk * sz₀.G := by
      have h1 := F'.hp1280_eq; have h2 := F₀.hp1280_eq; rw [hG_eq] at h1; omega
    exact Nat.mul_right_cancel hG_pos hmul
  have hB_eq : sz'.B = sz₀.B := by have h1 := F'.hp992_eq; have h2 := F₀.hp992_eq; omega
  have hw4 : Width.w32.bytes = 4 := rfl
  cases isV with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpZ
    have hbc0 := outputBufferCell_dk_accum F'
      (lin := nb * 16384) (h := hk) (b := bb)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hbb.1, by omega⟩
    have hmem0 := outputBufferCell_inMem hobp' hbc0
    rw [hw4] at hmem0 ⊢
    set pBase : ℤ := paramInt L 1088 .w64 + (hk * signedBits .w64 (paramInt L 1112 .w64) +
        bb * signedBits .w64 (paramInt L 1120 .w64) + nb * 16384) * 4
    have hpZ_eq : pZ = pBase := by
      rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 1088 .w64) (paramInt L 1112 .w64) (paramInt L 1120 .w64) hk bb (nb * 16384)]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
        paramInt L 1088 .w64 + (hk * signedBits .w64 (paramInt L 1112 .w64) +
          bb * signedBits .w64 (paramInt L 1120 .w64) + (nb * 16384 + (j : ℤ))) * 4 := by
      rw [hpZ_eq]; push_cast; rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
    rw [haddr_eq]
    exact outputBufferCell_dk_accum F'
      (lin := nb * 16384 + (j : ℤ)) (h := hk) (b := bb)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hbb.1, by omega⟩
  | true =>
    simp only [↓reduceIte] at hpZ
    have hbc0 := outputBufferCell_dv_accum F'
      (lin := nb * 16384) (h := hk) (b := bb)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hbb.1, by omega⟩
    have hmem0 := outputBufferCell_inMem hobp' hbc0
    rw [hw4] at hmem0 ⊢
    set pBase : ℤ := paramInt L 1128 .w64 + (hk * signedBits .w64 (paramInt L 1152 .w64) +
        bb * signedBits .w64 (paramInt L 1160 .w64) + nb * 16384) * 4
    have hpZ_eq : pZ = pBase := by
      rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 1128 .w64) (paramInt L 1152 .w64) (paramInt L 1160 .w64) hk bb (nb * 16384)]
      exact Int.emod_eq_of_lt hmem0.1 (by omega)
    have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
        paramInt L 1128 .w64 + (hk * signedBits .w64 (paramInt L 1152 .w64) +
          bb * signedBits .w64 (paramInt L 1160 .w64) + (nb * 16384 + (j : ℤ))) * 4 := by
      rw [hpZ_eq]; push_cast; rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
    rw [haddr_eq]
    exact outputBufferCell_dv_accum F'
      (lin := nb * 16384 + (j : ℤ)) (h := hk) (b := bb)
      ⟨by omega, by omega⟩ ⟨hhk.1, by omega⟩ ⟨hbb.1, by omega⟩

private theorem valid_top_op {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cx : ℤ}
    (E : LptEnvVals L sz₀ F₀ env cx)
    {op : SymTmaOp} (hchk_op : checkTopOp op = true) :
    op.Valid env Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  have hDec := eval_lpt_decoded E
  dsimp only at hDec
  obtain ⟨hnb_r, hbb_r, hbh_r, hmm_r, hEvNB, hEvBB, hEvBH, hEvHK, hEvNM, hEvMM⟩ := hDec
  set sec := cx / paramInt L 1304 .w32
  set rem := cx % paramInt L 1304 .w32
  set d   := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
  set nb  := rem / d
  set bh  := sec * paramInt L 1292 .w32 + rem % d
  set bb  := bh / ((sz₀.Hk * sz₀.G : ℕ) : ℤ)
  set bhH := bh % ((sz₀.Hk * sz₀.G : ℕ) : ℤ)
  set mMin := max 0 ((paramInt L 0 .w32 + 128 * nb - paramInt L 16 .w32) / 64)
  have hG_pos : (0 : ℤ) < (sz₀.G : ℤ) := by exact_mod_cast E.hG_pos
  have hnb_8192 : 0 ≤ nb ∧ nb < 8192 := ⟨hnb_r.1, by have := F₀.hNN_eq; have := F₀.hseqk_le; omega⟩
  have hbb_31 : 0 ≤ bb ∧ bb < 2 ^ 31 := ⟨hbb_r.1, by have := F₀.hB_lt31; omega⟩
  have hbh_31 : 0 ≤ bhH ∧ bhH < 2 ^ 31 := ⟨hbh_r.1, by have := F₀.hH_lt31; omega⟩
  have hdiv_nn : 0 ≤ bhH / (sz₀.G : ℤ) := Int.ediv_nonneg hbh_r.1 (by omega)
  have hdiv_lt : bhH / (sz₀.G : ℤ) < (sz₀.Hk : ℤ) := by
    rw [Int.ediv_lt_iff_lt_mul hG_pos]; push_cast at hbh_r; linarith
  have hdiv_31 : 0 ≤ bhH / (sz₀.G : ℤ) ∧ bhH / (sz₀.G : ℤ) < 2 ^ 31 :=
    ⟨hdiv_nn, by have := Int.ediv_le_self (sz₀.G : ℤ) hbh_r.1; omega⟩
  unfold checkTopOp at hchk_op
  split at hchk_op
  · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
    split_ifs <;> intro _ _ _ _ <;> trivial
  · -- Epilogue `bulkReduce` to `dKaccum` (`1556`) or `dVaccum` (`1529`), `cnt = 16384`
    next s pc addr =>
    intro _
    simp only [Bool.or_eq_true] at hchk_op
    rcases hchk_op with hdk | hdv
    · have haddr_ev := eval_isDkvAccumAddr E.hp1088 E.hp1112 E.hp1120 hEvHK hEvNB hEvBB hdiv_31 hnb_8192 hbb_31 hdk
      refine ⟨by decide, _, haddr_ev, dkv_bulk_store_valid hC hpre_all F₀ false E.hG_pos hnb_r ⟨hdiv_nn, hdiv_lt⟩ hbb_r rfl⟩
    · have haddr_ev := eval_isDkvAccumAddr E.hp1128 E.hp1152 E.hp1160 hEvHK hEvNB hEvBB hdiv_31 hnb_8192 hbb_31 hdv
      refine ⟨by decide, _, haddr_ev, dkv_bulk_store_valid hC hpre_all F₀ true E.hG_pos hnb_r ⟨hdiv_nn, hdiv_lt⟩ hbb_r rfl⟩
  · -- Pre-loop odd-tile `bulkReduce` to `dQaccum` (sites `2013`, `2027`), `cnt = 4096`
    next s pc0 pc1 pc2 pcTail addr =>
    simp only [Bool.and_eq_true] at hchk_op
    obtain ⟨hnm_chk, haddr_chk⟩ := hchk_op
    intro hpc
    have hpc2 : pc2.eval env ≠ some 0 := hpc pc2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
    have hm_lt : mMin < (sz₀.NM : ℤ) :=
      eval_isNotNmLeMMin hEvNM hEvMM ⟨Int.natCast_nonneg _, by omega⟩ ⟨hmm_r.1, by omega⟩ hnm_chk hpc2
    unfold isPreDqAddr at haddr_chk; split at haddr_chk
    · next hb idxT =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at haddr_chk
      obtain ⟨hhb_chk, hidx_chk⟩ := haddr_chk
      have hhb_ev := eval_isHbBH E.hp88 E.hp96 hEvBB hEvBH hbb_31 hbh_31 hhb_chk
      have eval_ml : ∀ u, isMMinLin u = true → u.eval env = some (mMin * 8192) := by
        intro u hu; unfold isMMinLin at hu; split at hu
        · next mmT =>
          have hm := hEvMM mmT hu
          have hsh13 : (2 : ℤ) ^ min (Int.toNat 13) Width.w32.bits = 8192 := by decide
          simp only [SymTerm.eval, hm, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, hsh13]
          congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · cases hu
      have hidx_cases : ∃ δ : ℤ, (δ = 0 ∨ δ = 4096) ∧ idxT.eval env = some (mMin * 8192 + δ) := by
        rcases hidx_chk with h0 | h1
        · exact ⟨0, Or.inl rfl, by simpa using eval_ml idxT h0⟩
        · split at h1
          · next ml =>
            have hml := eval_ml ml h1
            refine ⟨4096, Or.inr rfl, ?_⟩
            simp only [SymTerm.eval, hml, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
              toSigned_w32_eq (by omega : 0 ≤ mMin * 8192) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4096) (by omega)]
            congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
          · cases h1
      obtain ⟨δ, hδ, hidx_ev⟩ := hidx_cases
      set baseLin : ℤ := mMin * 8192 + δ
      have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by
        rcases hδ with rfl | rfl <;> omega
      have hbase_lt31 : baseLin < 2 ^ 31 := by rcases hδ with rfl | rfl <;> omega
      have haddr_ev :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (.var (.param 64 .w64))
            (.app2 (.shl { basic := .b, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                hb (.app1 (.cvt true .w32 true .w64 .w64) idxT))
              (.const 2))).eval env =
          some ((paramInt L 64 .w64 + (bb * paramInt L 96 .w64 +
            bhH * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
        have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hstep := add_shl2_mod64 (paramInt L 64 .w64) (bb * paramInt L 96 .w64 + bhH * paramInt L 88 .w64)
          baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
        simp only [SymTerm.eval, E.hp64, hhb_ev, hidx_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
          Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
        exact hstep
      refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ hbh_r hbb_r hbase_rng rfl⟩
    · cases haddr_chk
  · cases hchk_op

private theorem valid_l2050 {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cx : ℤ}
    (E : LptEnvVals L sz₀ F₀ env cx)
    (hIt100 : env (.iter 100) = some (
      let sec := cx / paramInt L 1304 .w32
      let rem := cx % paramInt L 1304 .w32
      let d   := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
      let mMin := max 0 ((paramInt L 0 .w32 + 128 * (rem / d) - paramInt L 16 .w32) / 64)
      mMin + ((sz₀.NM : ℤ) - mMin) % 2))
    (hIt101 : env (.iter 101) = some (
      let sec := cx / paramInt L 1304 .w32
      let rem := cx % paramInt L 1304 .w32
      let d   := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
      let mMin := max 0 ((paramInt L 0 .w32 + 128 * (rem / d) - paramInt L 16 .w32) / 64)
      (mMin + ((sz₀.NM : ℤ) - mMin) % 2) * 8192))
    {vc : SymLoopVCExt} (hvc_chk : checkL2050 vc = true) :
    vc.Valid env Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) := by
  obtain ⟨epc0, epc1, epcTail, er, br, cNm, ops1, rfl,
    hne1_chk, hle_chk, hcNm_chk, he6029, he6030, he6031, hb6029, hb6030, hb6031, hops1⟩ :=
    checkL2050_elim hvc_chk
  unfold SymLoopVCExt.Valid; intro hpc_entry
  have hDec := eval_lpt_decoded E
  dsimp only at hDec
  obtain ⟨hnb_r, hbb_r, hbh_r, hmm_r, hEvNB, hEvBB, hEvBH, hEvHK, hEvNM, hEvMM⟩ := hDec
  set sec := cx / paramInt L 1304 .w32
  set rem := cx % paramInt L 1304 .w32
  set d   := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
  set nb  := rem / d
  set bh  := sec * paramInt L 1292 .w32 + rem % d
  set bb  := bh / ((sz₀.Hk * sz₀.G : ℕ) : ℤ)
  set bhH := bh % ((sz₀.Hk * sz₀.G : ℕ) : ℤ)
  set mMin := max 0 ((paramInt L 0 .w32 + 128 * nb - paramInt L 16 .w32) / 64)
  set mStart := mMin + ((sz₀.NM : ℤ) - mMin) % 2
  have hNM_le : (sz₀.NM : ℤ) ≤ 16384 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
  have hNM_nn : 0 ≤ (sz₀.NM : ℤ) := Int.natCast_nonneg _
  have hm_lt : mMin < (sz₀.NM : ℤ) :=
    eval_isNotNmLeMMin hEvNM hEvMM ⟨hNM_nn, by omega⟩ ⟨hmm_r.1, by omega⟩ hle_chk
      (hpc_entry epc1 (List.Mem.tail _ (List.Mem.head _)))
  have hm_ne1 : (sz₀.NM : ℤ) ≠ mMin + 1 :=
    eval_isNotNmEqMMin1 hEvNM hEvMM ⟨hNM_nn, by omega⟩ ⟨hmm_r.1, by omega⟩ hne1_chk
      (hpc_entry epc0 (List.Mem.head _))
  have hmStart_props : 0 ≤ mStart ∧ mStart + 2 ≤ (sz₀.NM : ℤ) ∧ ((sz₀.NM : ℤ) - mStart) % 2 = 0 := by
    dsimp only [mStart]; omega
  have hbb_31 : 0 ≤ bb ∧ bb < 2 ^ 31 := ⟨hbb_r.1, by have := F₀.hB_lt31; omega⟩
  have hbh_31 : 0 ≤ bhH ∧ bhH < 2 ^ 31 := ⟨hbh_r.1, by have := F₀.hH_lt31; omega⟩
  have lookup3 : ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
      ([((3, 6029), tInv6029), ((3, 6030), tInv6030), ((3, 6031), tInv6031)] : List (RegKey × SymTerm)).lookup (tyCode τ, i) = some tInv →
      (τ = .bits .w32 ∧ i = 6029 ∧ tInv = tInv6029) ∨
      (τ = .bits .w32 ∧ i = 6030 ∧ tInv = tInv6030) ∨
      (τ = .bits .w32 ∧ i = 6031 ∧ tInv = tInv6031) := by
    intro τ i tInv hlu
    have hτ3 : tyCode τ = 3 → τ = .bits .w32 := by
      cases τ with | pred => simp [tyCode] | bits w => cases w <;> simp [tyCode]
    dsimp only [List.lookup] at hlu
    by_cases h1 : ((tyCode τ, i) == (3, 6029)) = true
    · rw [h1] at hlu; have h1' : tyCode τ = 3 ∧ i = 6029 := by simpa [BEq.beq] using h1
      exact Or.inl ⟨hτ3 h1'.1, h1'.2, Option.some.inj hlu.symm⟩
    · simp only [Bool.eq_false_iff.mpr h1] at hlu
      by_cases h2 : ((tyCode τ, i) == (3, 6030)) = true
      · rw [h2] at hlu; have h2' : tyCode τ = 3 ∧ i = 6030 := by simpa [BEq.beq] using h2
        exact Or.inr (Or.inl ⟨hτ3 h2'.1, h2'.2, Option.some.inj hlu.symm⟩)
      · simp only [Bool.eq_false_iff.mpr h2] at hlu
        by_cases h3 : ((tyCode τ, i) == (3, 6031)) = true
        · rw [h3] at hlu; have h3' : tyCode τ = 3 ∧ i = 6031 := by simpa [BEq.beq] using h3
          exact Or.inr (Or.inr ⟨hτ3 h3'.1, h3'.2, Option.some.inj hlu.symm⟩)
        · simp only [Bool.eq_false_iff.mpr h3] at hlu; cases hlu
  have eval_invs : ∀ (k : Nat), mStart + 2 * (k : ℤ) + 2 ≤ (sz₀.NM : ℤ) →
      let envK := updEnv env (.iter 1) (some (k : ℤ))
      tInv6029.eval envK = some ((k : ℤ) * 16384) ∧
      tInv6030.eval envK = some (mStart * 8192 + (k : ℤ) * 16384) ∧
      tInv6031.eval envK = some (mStart + 2 * (k : ℤ)) := by
    intro k hk envK
    have hk_it : envK (.iter 1) = some (k : ℤ) := by simp [envK, updEnv]
    have hk_100 : envK (.iter 100) = some mStart := by simp [envK, updEnv, hIt100, mStart, mMin, nb, d, rem, sec]
    have hk_101 : envK (.iter 101) = some (mStart * 8192) := by simp [envK, updEnv, hIt101, mStart, mMin, nb, d, rem, sec]
    have h6029 : tInv6029.eval envK = some ((k : ℤ) * 16384) := by
      simp only [tInv6029, SymTerm.eval, hk_it, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (by omega : 0 ≤ (k : ℤ)) (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega)]
      congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have h6030 : tInv6030.eval envK = some (mStart * 8192 + (k : ℤ) * 16384) := by
      simp only [tInv6030, SymTerm.eval, hk_101, h6029, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (by omega : 0 ≤ mStart * 8192) (by omega),
        toSigned_w32_eq (by omega : 0 ≤ (k : ℤ) * 16384) (by omega)]
      congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have h6031 : tInv6031.eval envK = some (mStart + 2 * (k : ℤ)) := by
      have hm2 : ((k : ℤ) * 2) % 2 ^ Width.w32.bits = 2 * (k : ℤ) := by
        rw [mul_comm]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      simp only [tInv6031, SymTerm.eval, hk_100, hk_it, Option.bind_eq_bind, Option.bind_some, Option.map_some,
        Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
        toSigned_w32_eq (by omega : 0 ≤ (k : ℤ)) (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), hm2,
        toSigned_w32_eq (by omega : 0 ≤ mStart) (by omega),
        toSigned_w32_eq (by omega : 0 ≤ 2 * (k : ℤ)) (by omega)]
      congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    exact ⟨h6029, h6030, h6031⟩
  refine ⟨fun k => mStart + 2 * (k : ℤ) + 2 ≤ (sz₀.NM : ℤ), by simp [hmStart_props.2.1], ?_, ?_⟩
  · -- Entry invariant at `k = 0`
    intro τ i tInv hlu z hz
    have h0 := eval_invs 0 (by simp [hmStart_props.2.1])
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at h0
    rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [h0.1] at hz; simp only [Option.some.injEq] at hz; subst hz
      split at he6029
      · next hget => rw [hget]; rfl
      · cases he6029
    · rw [h0.2.1] at hz; simp only [Option.some.injEq] at hz; subst hz
      exact eval_isMStartLin hEvNM hEvMM ⟨hNM_nn, hNM_le⟩ ⟨hmm_r.1, hm_lt⟩ he6030
    · rw [h0.2.2] at hz; simp only [Option.some.injEq] at hz; subst hz
      exact eval_isMStart hEvNM hEvMM ⟨hNM_nn, hNM_le⟩ ⟨hmm_r.1, hm_lt⟩ he6031
  · -- Loop step (`k`)
    intro k hk_inv
    let envK := updEnv env (.iter 1) (some (k : ℤ))
    have hEK : LptEnvVals L sz₀ F₀ envK cx := {
      hp0 := by simp [envK, updEnv, E.hp0], hp16 := by simp [envK, updEnv, E.hp16]
      hp64 := by simp [envK, updEnv, E.hp64], hp88 := by simp [envK, updEnv, E.hp88]
      hp96 := by simp [envK, updEnv, E.hp96], hp972 := by simp [envK, updEnv, E.hp972]
      hp1088 := by simp [envK, updEnv, E.hp1088], hp1112 := by simp [envK, updEnv, E.hp1112]
      hp1120 := by simp [envK, updEnv, E.hp1120], hp1128 := by simp [envK, updEnv, E.hp1128]
      hp1152 := by simp [envK, updEnv, E.hp1152], hp1160 := by simp [envK, updEnv, E.hp1160]
      hp1168 := by simp [envK, updEnv, E.hp1168], hp1172 := by simp [envK, updEnv, E.hp1172]
      hp1176 := by simp [envK, updEnv, E.hp1176], hp1280 := by simp [envK, updEnv, E.hp1280]
      hp1284 := by simp [envK, updEnv, E.hp1284], hp1288 := by simp [envK, updEnv, E.hp1288]
      hp1292 := by simp [envK, updEnv, E.hp1292], hp1296 := by simp [envK, updEnv, E.hp1296]
      hp1300 := by simp [envK, updEnv, E.hp1300], hp1304 := by simp [envK, updEnv, E.hp1304]
      hp1308 := by simp [envK, updEnv, E.hp1308], hp1312 := by simp [envK, updEnv, E.hp1312]
      hp1316 := by simp [envK, updEnv, E.hp1316], hp1320 := by simp [envK, updEnv, E.hp1320]
      hp1324 := by simp [envK, updEnv, E.hp1324], hp1328 := by simp [envK, updEnv, E.hp1328]
      hcx := by simp [envK, updEnv, E.hcx], hcx_r := E.hcx_r, hcx_31 := E.hcx_31
      hG_pos := E.hG_pos, hNN_pos := E.hNN_pos, hHB_31 := E.hHB_31
    }
    have hDecK := eval_lpt_decoded hEK
    dsimp only at hDecK
    obtain ⟨_, _, _, _, _, hEvBBK, hEvBHK, _, hEvNMK, hEvMMK⟩ := hDecK
    have hK : tInv6029.eval envK = some ((k : ℤ) * 16384) ∧
        tInv6030.eval envK = some (mStart * 8192 + (k : ℤ) * 16384) ∧
        tInv6031.eval envK = some (mStart + 2 * (k : ℤ)) := eval_invs k hk_inv
    refine ⟨envK, fun v hv => by simp [envK, updEnv, hv 1 List.mem_cons_self], by simp [envK, updEnv],
      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
    · -- All 4 loop-body `dQaccum` bulkReduce writes
      intro op hop
      have hop_chk := hops1 op hop
      unfold checkL2050Op at hop_chk; split at hop_chk
      · next s pc addr =>
        intro _
        unfold isLoopDqAddr at hop_chk; split at hop_chk
        · next hb lin =>
          simp only [Bool.and_eq_true, symTermEq_iff] at hop_chk
          obtain ⟨hhb_chk, rfl⟩ := hop_chk
          have hhb_ev := eval_isHbBH hEK.hp88 hEK.hp96 hEvBBK hEvBHK hbb_31 hbh_31 hhb_chk
          set baseLin : ℤ := mStart * 8192 + (k : ℤ) * 16384
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by omega
          have hbase_lt31 : baseLin < 2 ^ 31 := by omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 64 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    hb (.app1 (.cvt true .w32 true .w64 .w64) tInv6030))
                  (.const 2))).eval envK =
              some ((paramInt L 64 .w64 + (bb * paramInt L 96 .w64 +
                bhH * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hstep := add_shl2_mod64 (paramInt L 64 .w64) (bb * paramInt L 96 .w64 + bhH * paramInt L 88 .w64)
              baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
            simp only [SymTerm.eval, hEK.hp64, hhb_ev, hK.2.1, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
              Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
            exact hstep
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ hbh_r hbb_r hbase_rng rfl⟩
        · next hb c msl off =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, symTermEq_iff] at hop_chk
          obtain ⟨⟨⟨hhb_chk, hc_cases⟩, hmsl_chk⟩, rfl⟩ := hop_chk
          have hhb_ev := eval_isHbHB hEK.hp88 hEK.hp96 hEvBBK hEvBHK hbb_31 hbh_31 hhb_chk
          have hmsl_ev : msl.eval envK = some (mStart * 8192) :=
            eval_isMStartLin hEvNMK hEvMMK ⟨hNM_nn, hNM_le⟩ ⟨hmm_r.1, hm_lt⟩ hmsl_chk
          have hc_div : (c = 16384 ∧ c / 4 = 4096) ∨ (c = 32768 ∧ c / 4 = 8192) ∨ (c = 49152 ∧ c / 4 = 12288) := by
            rcases hc_cases with (rfl | rfl) | rfl <;> omega
          set baseOff : ℤ := mStart * 8192 + (k : ℤ) * 16384
          set baseLin : ℤ := baseOff + c / 4
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 4096 ≤ (sz₀.NM : ℤ) * 8192 := by
            rcases hc_div with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
          have hmw : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
              (.app2 (.ibin .add { basic := .s, width := .w32 }) msl tInv6029)
              (.const 4)).eval envK = some ((baseOff * 4) % 2 ^ 64) := by
            have hadd_m : baseOff % 2 ^ Width.w32.bits = baseOff :=
              Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            simp only [SymTerm.eval, hmsl_ev, hK.1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, IBin.eval, ITy.read, ↓reduceIte, reduceCtorEq,
              toSigned_w32_eq (by omega : 0 ≤ mStart * 8192) (by omega),
              toSigned_w32_eq (by omega : 0 ≤ (k : ℤ) * 16384) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4) (by omega)]
            rw [show mStart * 8192 + (k : ℤ) * 16384 = baseOff from rfl, hadd_m,
              toSigned_w32_eq (by omega : 0 ≤ baseOff) (by omega)]
            rfl
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    (.var (.param 64 .w64))
                    (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                  (.const c))
                (.app2 (.mulWide { basic := .s, width := .w32 })
                  (.app2 (.ibin .add { basic := .s, width := .w32 }) msl tInv6029)
                  (.const 4))).eval envK =
              some ((paramInt L 64 .w64 + (bb * paramInt L 96 .w64 +
                bhH * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hstep := add_shl2_c_mw_mod64 (paramInt L 64 .w64)
              (bb * paramInt L 96 .w64 + bhH * paramInt L 88 .w64) c baseOff
              F₀.hp64_rng (by rcases hc_div with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) ⟨by omega, by omega⟩
            have hstep' : ((((Fn2.eval (.shl { basic := .b, width := .w64 }) ((bb * paramInt L 96 .w64 + bhH * paramInt L 88 .w64) % 2 ^ 64) 2).bind fun vs =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (paramInt L 64 .w64) vs).bind fun va =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb ((baseOff * 4) % 2 ^ 64)) =
                some ((paramInt L 64 .w64 + (bb * paramInt L 96 .w64 + bhH * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
              have h1 : ((((Fn2.eval (.shl { basic := .b, width := .w64 }) ((bb * paramInt L 96 .w64 + bhH * paramInt L 88 .w64) % 2 ^ 64) 2).bind fun vs =>
                  Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (paramInt L 64 .w64) vs).bind fun va =>
                  Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
                  Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb ((baseOff * 4) % 2 ^ 64)) =
                  some ((paramInt L 64 .w64 + (bb * paramInt L 96 .w64 + bhH * paramInt L 88 .w64) * 4 + c + baseOff * 4) % 2 ^ 64) := by
                simpa only [Option.bind_assoc] using hstep
              rw [h1]; congr 1; congr 1
              have hc4 : c / 4 * 4 = c := by rcases hc_div with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              dsimp only [baseLin]; linarith
            change ((SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.var (.param 64 .w64))
                  (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                (.const c)).eval envK).bind (fun vb =>
              ((SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .add { basic := .s, width := .w32 }) msl tInv6029)
                (.const 4)).eval envK).bind fun vmw =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb vmw) = _
            rw [hmw]
            simp only [SymTerm.eval, hEK.hp64, hhb_ev, Option.bind_eq_bind, Option.bind_some]
            exact hstep'
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hpre_all F₀ hbh_r hbb_r hbase_rng rfl⟩
        · cases hop_chk
      · cases hop_chk
    · -- Back-edge (`k → k + 1`)
      intro _ hcond
      have hNm_ev := hEvNMK cNm hcNm_chk
      have hcond_ev : (SymTerm.app2 (.setp .lt ⟨.s, .w32⟩)
          (.app2 (.ibin .add ⟨.s, .w32⟩) tInv6031 (.const 2)) cNm).eval envK =
          some (if mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) then 1 else 0) := by
        have hm2 : (mStart + 2 * (k : ℤ) + 2) % 2 ^ Width.w32.bits = mStart + 2 * (k : ℤ) + 2 :=
          Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        simp only [SymTerm.eval, hK.2.2, hNm_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, Cmp.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (by omega : 0 ≤ mStart + 2 * (k : ℤ)) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), hm2,
          toSigned_w32_eq (by omega : 0 ≤ mStart + 2 * (k : ℤ) + 2) (by omega),
          toSigned_w32_eq hNM_nn (by omega)]
        by_cases hlt : mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) <;> simp [hlt]
      rw [hcond_ev] at hcond
      have hlt_nm : mStart + 2 * (k : ℤ) + 2 < (sz₀.NM : ℤ) := by
        by_contra hge; simp [hge] at hcond
      have hk1_inv : mStart + 2 * ((k + 1 : Nat) : ℤ) + 2 ≤ (sz₀.NM : ℤ) := by
        push_cast; omega
      have hS := eval_invs (k + 1) hk1_inv
      refine ⟨hk1_inv, fun τ i tInv hlu z hz => ?_⟩
      rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [hS.1, Option.some.injEq] at hz; subst hz
        rw [hb6029]
        simp only [SymTerm.eval, hK.1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (by omega : 0 ≤ (k : ℤ) * 16384) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega)]
        congr 1; push_cast
        rw [show (k : ℤ) * 16384 + 16384 = ((k : ℤ) + 1) * 16384 by ring]
        exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      · rw [hS.2.1, Option.some.injEq] at hz; subst hz
        rw [hb6030]
        simp only [SymTerm.eval, hK.2.1, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (by omega : 0 ≤ mStart * 8192 + (k : ℤ) * 16384) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 16384) (by omega)]
        congr 1; push_cast
        rw [show mStart * 8192 + (k : ℤ) * 16384 + 16384 = mStart * 8192 + ((k : ℤ) + 1) * 16384 by ring]
        exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      · rw [hS.2.2, Option.some.injEq] at hz; subst hz
        rw [hb6031]
        simp only [SymTerm.eval, hK.2.2, Option.bind_eq_bind, Option.bind_some, Option.map_some,
          Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
          toSigned_w32_eq (by omega : 0 ≤ mStart + 2 * (k : ℤ)) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
        congr 1; push_cast
        rw [show mStart + 2 * (k : ℤ) + 2 = mStart + 2 * ((k : ℤ) + 1) by ring]
        exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)

/-! ## 5. Main Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

set_option maxHeartbeats 1600000 in
private theorem sgrid_frame_and_footprint_of_checkFp
    {m n : Nat} {L : Launch 𝕜} {body : Stmt} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hchk : checkFpOut (fpExecStmtExt (stmtAsyncDsts body).eraseDups loopHints [] [] [] FpTree.empty [] 0 body) = true)
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 384)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  unfold checkFpOut at hchk
  cases hfp : fpExecStmtExt (stmtAsyncDsts body).eraseDups loopHints [] [] [] FpTree.empty [] 0 body with
  | none => simp [hfp] at hchk
  | some out =>
    rw [hfp] at hchk
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hchk
    cases hl : out.loops with
    | nil => simp [hl] at hchk
    | cons vc0 rest =>
      cases rest with
      | nil => simp [hl] at hchk
      | cons vc1 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hl] at hchk
        | nil =>
          simp only [hl, Bool.and_eq_true] at hchk
          obtain ⟨⟨⟨⟨hexOut, hroNil⟩, hshNil⟩, hops_chk⟩, hvc0_chk, hvc1_chk⟩ := hchk
          obtain ⟨sz₀, s₀, i₀, hpre₀⟩ := hpre_ex
          have F₀ := extract_pre_facts hC hpre₀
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
          have hmain :=
            sgrid_footprint_of_fpExecExt_noPairStraddle (𝕜 := 𝕜) (L := L) (body := body)
              (regs := regs) (M₀ := M₀)
              (AW := AllowedWrite L M₀) (AR := fun _ _ => True)
              (hints := loopHints) (assumes := []) (roHints := []) (shflSites := [])
              (sp := fun _ _ _ _ => True)
              hfp
              (by rw [hexOut]; intro h; cases h)
              (fun c tid => by
                set cid := (L.cta c.val).ctaid
                obtain ⟨hcx_lt, _, _⟩ := hcta_bounds c
                change cid.x < L.nctaid.x at hcx_lt
                have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcx_lt31 : cid.x < 2 ^ 31 := by have := hC.2.1; omega
                have hcx_grid : cid.x < sz₀.NN * (sz₀.Hk * sz₀.G) * sz₀.B := F₀.hgx ▸ hcx_lt
                have hG_pos : 0 < sz₀.G := by
                  by_contra h0; have : sz₀.G = 0 := by omega
                  simp [this] at hcx_grid
                have hNN_pos : 0 < sz₀.NN := by
                  by_contra h0; have : sz₀.NN = 0 := by omega
                  simp [this] at hcx_grid
                have hNNHB_lt31 : (sz₀.NN : ℤ) * ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by
                  have := hC.2.1; rw [F₀.hgx] at this; exact_mod_cast this
                have hHB_lt31 : ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) < 2 ^ 31 := by
                  have h1 : 1 * (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) ≤
                      (sz₀.NN : ℤ) * (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) :=
                    mul_le_mul_of_nonneg_right (by omega) (by nlinarith)
                  linarith
                let sec : ℤ := (cid.x : ℤ) / paramInt L 1304 .w32
                let rem : ℤ := (cid.x : ℤ) % paramInt L 1304 .w32
                let d   : ℤ := if sec < paramInt L 1328 .w32 then paramInt L 1292 .w32 else paramInt L 1316 .w32
                let mMin : ℤ := max 0 ((paramInt L 0 .w32 + 128 * (rem / d) - paramInt L 16 .w32) / 64)
                let mStart : ℤ := mMin + ((sz₀.NM : ℤ) - mMin) % 2
                let env : Var → Option ℤ := fun v =>
                  match v with
                  | .sreg .ctaidX => some (cid.x : ℤ)
                  | .iter 100 => some mStart
                  | .iter 101 => some (mStart * 8192)
                  | .param off w =>
                    match MemRead.load L.param off w with
                    | some (.int z) => if 0 ≤ z ∧ z < 2 ^ w.bits then some z else none
                    | _ => none
                  | _ => none
                have hok : FpEnvOk (L.cta c.val) tid.val env := {
                  noInit := fun _ _ => rfl
                  sreg32 := fun sr _ v hv z hz => by
                    cases sr <;> simp [env] at hz
                    subst hz
                    simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                      show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                    subst hv; exact ⟨rfl, by dsimp only [cid] at hcx_lt31; omega⟩
                  sreg64 := fun sr hw _ _ _ hz => by cases sr <;> simp [env, SReg.width] at hw hz
                  param := fun off w v hv z hz => by
                    rw [hcta_param] at hv
                    have hv' : MemRead.load L.param off w = some v := hv
                    simp only [env, hv'] at hz
                    cases v with
                    | int z' =>
                      simp only at hz
                      split_ifs at hz with hfit
                      cases hz
                      refine ⟨by simp [Val.bits?, Int.emod_eq_of_lt hfit.1 hfit.2],
                        by simp [Val.Fits, hfit.1, hfit.2]⟩
                    | num _ _ | pair _ _ => cases hz
                }
                have mkp : ∀ off w, MemRead.load L.param off w = some (.int (paramInt L off w)) →
                    0 ≤ paramInt L off w → paramInt L off w < 2 ^ w.bits →
                    env (.param off w) = some (paramInt L off w) := by
                  intro off w hl h0 h1; simp [env, hl, h0, h1]
                have hE : LptEnvVals L sz₀ F₀ env (cid.x : ℤ) := {
                  hp0 := mkp 0 .w32 F₀.hload_0 (by have := F₀.hseqq_pos; omega) (by have := F₀.hseqq_le; simp [Width.bits]; omega)
                  hp16 := mkp 16 .w32 F₀.hload_16 (by rw [F₀.hp16_eq]; exact Int.natCast_nonneg _) (by rw [F₀.hp16_eq]; have := F₀.hseqk_le; simp [Width.bits]; omega)
                  hp64 := mkp 64 .w64 F₀.hload_64 F₀.hp64_rng.1 F₀.hp64_rng.2
                  hp88 := mkp 88 .w64 F₀.hload_88 F₀.hp88_rng.1 F₀.hp88_rng.2
                  hp96 := mkp 96 .w64 F₀.hload_96 F₀.hp96_rng.1 F₀.hp96_rng.2
                  hp972 := by rw [← F₀.hp972_eq]; exact mkp 972 .w32 F₀.hload_972 (by rw [F₀.hp972_eq]) (by rw [F₀.hp972_eq]; decide)
                  hp1088 := mkp 1088 .w64 F₀.hload_1088 F₀.hp1088_rng.1 F₀.hp1088_rng.2
                  hp1112 := mkp 1112 .w64 F₀.hload_1112 F₀.hp1112_rng.1 F₀.hp1112_rng.2
                  hp1120 := mkp 1120 .w64 F₀.hload_1120 F₀.hp1120_rng.1 F₀.hp1120_rng.2
                  hp1128 := mkp 1128 .w64 F₀.hload_1128 F₀.hp1128_rng.1 F₀.hp1128_rng.2
                  hp1152 := mkp 1152 .w64 F₀.hload_1152 F₀.hp1152_rng.1 F₀.hp1152_rng.2
                  hp1160 := mkp 1160 .w64 F₀.hload_1160 F₀.hp1160_rng.1 F₀.hp1160_rng.2
                  hp1168 := by rw [← F₀.hp1168_eq]; exact mkp 1168 .w32 F₀.hload_1168 (by rw [F₀.hp1168_eq]; omega) (by rw [F₀.hp1168_eq]; have := F₀.hG_lt31; simp [Width.bits]; omega)
                  hp1172 := mkp 1172 .w32 F₀.hload_1172 F₀.hp1172_rng.1 F₀.hp1172_rng.2
                  hp1176 := mkp 1176 .w32 F₀.hload_1176 F₀.hp1176_rng.1 F₀.hp1176_rng.2
                  hp1280 := by rw [← F₀.hp1280_eq]; exact mkp 1280 .w32 F₀.hload_1280 (by rw [F₀.hp1280_eq]; exact Int.natCast_nonneg _) (by rw [F₀.hp1280_eq]; have := F₀.hH_lt31; simp [Width.bits]; omega)
                  hp1284 := mkp 1284 .w32 F₀.hload_1284 F₀.hp1284_rng.1 F₀.hp1284_rng.2
                  hp1288 := mkp 1288 .w32 F₀.hload_1288 F₀.hp1288_rng.1 F₀.hp1288_rng.2
                  hp1292 := mkp 1292 .w32 F₀.hload_1292 (by have := F₀.hp1292_pos; omega) (by have := F₀.hp1292_lt31; simp [Width.bits]; omega)
                  hp1296 := mkp 1296 .w32 F₀.hload_1296 F₀.hp1296_rng.1 F₀.hp1296_rng.2
                  hp1300 := mkp 1300 .w32 F₀.hload_1300 F₀.hp1300_rng.1 F₀.hp1300_rng.2
                  hp1304 := mkp 1304 .w32 F₀.hload_1304 (by rw [F₀.hp1304_eq]; have := F₀.hp1292_pos; nlinarith) (by have := F₀.hp1304_lt31; simp [Width.bits]; omega)
                  hp1308 := mkp 1308 .w32 F₀.hload_1308 F₀.hp1308_rng.1 F₀.hp1308_rng.2
                  hp1312 := mkp 1312 .w32 F₀.hload_1312 F₀.hp1312_rng.1 F₀.hp1312_rng.2
                  hp1316 := mkp 1316 .w32 F₀.hload_1316 (by rw [F₀.hp1316_eq]; split_ifs; omega; exact Int.emod_nonneg _ (by have := F₀.hp1292_pos; omega)) (by have := F₀.hp1316_lt31; simp [Width.bits]; omega)
                  hp1320 := mkp 1320 .w32 F₀.hload_1320 F₀.hp1320_rng.1 F₀.hp1320_rng.2
                  hp1324 := mkp 1324 .w32 F₀.hload_1324 F₀.hp1324_rng.1 F₀.hp1324_rng.2
                  hp1328 := mkp 1328 .w32 F₀.hload_1328
                    (by rw [F₀.hp1328_eq]; exact Int.ediv_nonneg (by nlinarith) (by have := F₀.hp1292_pos; omega))
                    (by rw [F₀.hp1328_eq]; have := hHB_lt31; have : (((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ)) / paramInt L 1292 .w32 ≤ ((sz₀.Hk * sz₀.G : ℕ) : ℤ) * (sz₀.B : ℤ) := Int.ediv_le_self _ (by nlinarith); simp only [Width.bits]; omega)
                  hcx := rfl
                  hcx_r := ⟨Int.natCast_nonneg _, by exact_mod_cast hcx_grid⟩
                  hcx_31 := by exact_mod_cast hcx_lt31
                  hG_pos := hG_pos, hNN_pos := hNN_pos, hHB_31 := hHB_lt31
                }
                refine ⟨env, hok, (fun _ h => nomatch h), ?_, (by rw [hroNil]; intro _ h; cases h), (by rw [hshNil]; intro _ h; cases h), ?_⟩
                · intro op hop
                  exact valid_top_op hC hpre_all F₀ hE (hops_chk op hop)
                · rw [hl]; intro vc hvc
                  rcases List.mem_cons.mp hvc with rfl | hvc'
                  · obtain ⟨epc, er, br, c0, ops0, rfl, hops0⟩ := checkL1720_elim hvc0_chk
                    unfold SymLoopVCExt.Valid; intro _
                    refine ⟨fun _ => True, trivial, (fun _ _ _ h => by simp at h), fun k _ => ?_⟩
                    refine ⟨updEnv env (.iter 0) (some (k : ℤ)),
                      fun v hv => by simp [updEnv, hv 0 List.mem_cons_self], by simp [updEnv],
                      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
                      fun _ _ => ⟨trivial, fun _ _ _ h => by simp at h⟩⟩
                    intro op hop
                    have hld := hops0 op hop
                    unfold checkLoadOnly at hld; split at hld
                    · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
                      split_ifs <;> intro _ _ _ _ <;> trivial
                    · cases hld
                  · rcases List.mem_cons.mp hvc' with rfl | hnil
                    · exact valid_l2050 hC hpre_all F₀ hE rfl rfl hvc1_chk
                    · cases hnil)
              hm8
              hsteps
          refine And.intro ?_ hmain.2.2
          intro a ha
          have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w ⟨hw, hcell⟩
            subst hw
            have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inr (hcell sz₀ s₀ i₀ hpre₀))
            have hw4 : Width.w32.bytes = 4 := rfl
            rw [hw4] at hdisj ⊢
            rcases hdisj with h1 | h2
            · right; exact_mod_cast h1
            · left; exact_mod_cast h2
          exact hmain.2.1 a hfar (hnp a)

/-- **Main Concrete Theorem** for FA-3 `FlashAttnBwdSm90` (`b2656a37e7`, GQA=1, causal LPT=1, non-det):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, `L.cluster = ⟨1, 1, 1⟩`, any initial
global memory `M₀` with `M₀.CellsLe8` and no `.pair` cell strictly straddling a non-output address,
EVERY multi-CTA `SGridStep*` reachable state `g` from `SGridConfig.init body L regs M₀` satisfies:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`. -/
theorem sgrid_frame_and_footprint
    {m n : Nat} {L : Launch 𝕜} {regs : Fin m → Fin n → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hcluster : L.cluster = ⟨1, 1, 1⟩)
    (hm : m ≤ L.nctaid.x * L.nctaid.y * L.nctaid.z)
    (hn : n = 384)
    (hm8 : M₀.CellsLe8)
    (hnp : ∀ a : Addr, ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    (hpre_ex : ∃ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀)
    (hpre_all : ∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) :=
  sgrid_frame_and_footprint_of_checkFp checkOut_eq hC hcluster hm hn hm8 hnp hpre_ex hpre_all hsteps

#print axioms sgrid_frame_and_footprint

end ConcreteProof

end FA_3.FlashAttnBwdSm90.b2656a37e7.Concrete
