import Lowered.CUDA.flash_attention_3.src.hopper.instantiations.flash_bwd_hdim128_bf16_sm90.sm90.flash_bwd_hdim128_bf16_sm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCertExt
import Reconstruct.StructuralCert
import Reconstruct.StructuralReplay
import Reconstruct.StructuralTactic
import Reconstruct.SummaryTactic

/-! # Concrete Multi-CTA `SGridStep*` Frame & Footprint Proof for FA-3 `FlashAttnBwdSm90` (`54aefe98c6`)

Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) concrete operational proof connecting the compiled PTX of
`FlashAttnBwdSm90` (`hdim=128, bf16, GQA=0, LPT=0, TileShape_MNK=(80,128,128), SingleTileScheduler`)
directly via `sgrid_footprint_of_fpExecExt_noPairStraddle` to:
1. `(memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global)` (exact global memory frame), and
2. `∀ c, ∀ op ∈ (g.ctas c).sh.inflight, AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op`

covering all 20 producer TMA loads (12 top-level + 8 inside loop `1752`), all 6 `bulkReduce`
writes to `dQaccum` (4 inside loop `1178` + 2 post-loop odd-tile writes), and all 4 epilogue
4D TMA stores to `dK` (`1216`) and `dV` (`1408`).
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
open PtxSem.Symbolic.Reconstruct.StructuralReplay
open PtxSem.Symbolic.Reconstruct.StructuralTactic
open PtxSem.Symbolic.Reconstruct.Summary
open PtxSem.Symbolic.Reconstruct.SummaryTactic
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.«54aefe98c6».Concrete

/-! ## 1. Compiled PTX, Loop Hints, and Structural Certificate Matchers -/

private def ptx : String :=
  include_str "../../kernel.ptx"

private def body : Stmt :=
  stmt_of% ptx "_ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi80EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb0ELb0ELb0ELb0ELb0ELb1ELb0ELb1ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_19SingleTileSchedulerILb0ELb0ELb0ELi128EEEEEEEEEvNT_6ParamsE"

private def adList : List (Ty × Nat) := (stmtAsyncDsts body).eraseDups

private def nmMulHiTerm : SymTerm :=
  .app2 (.ibin .mulHi { basic := .s, width := .w32 })
    (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79))
    (.const 1717986919)

private def nmTerm : SymTerm :=
  .app2 (.ibin .max { basic := .s, width := .w32 })
    (.app2 (.ibin .add { basic := .s, width := .w32 })
      (.app2 (.shr { basic := .s, width := .w32 }) nmMulHiTerm (.const 5))
      (.app2 (.shr { basic := .u, width := .w32 }) nmMulHiTerm (.const 31)))
    (.const 1)

private def nmEvenTerm : SymTerm :=
  .app2 (.ibin .sub { basic := .s, width := .w32 })
    nmTerm
    (.app2 (.ibin .and { basic := .b, width := .w32 }) nmTerm (.const 1))

private def twoKTerm : SymTerm :=
  .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2)

private def remKTerm : SymTerm :=
  .app2 (.ibin .sub { basic := .s, width := .w32 }) nmEvenTerm twoKTerm

private def r38PostTerm : SymTerm :=
  .app2 (.ibin .mulLo { basic := .s, width := .w32 })
    (.app2 (.ibin .sub { basic := .s, width := .w32 }) nmEvenTerm (.const 2))
    (.const 10240)

private def loopHints : List FpLoopHintExt :=
  [{ site := 1752, iterVar := 0, invModified := [] },
   { site := 1178, iterVar := 1,
     invModified := [((3, 6854), .var (.iter 1)), ((3, 6855), twoKTerm), ((3, 6856), remKTerm)],
     postModified := [((3, 5617), r38PostTerm)] }]

private def isNmMulHi : SymTerm → Bool
  | .app2 (.ibin .mulHi { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 79))
      (.const 1717986919) => true
  | _ => false

private def isNmTerm : SymTerm → Bool
  | .app2 (.ibin .max { basic := .s, width := .w32 })
      (.app2 (.ibin .add { basic := .s, width := .w32 })
        (.app2 (.shr { basic := .s, width := .w32 }) a (.const 5))
        (.app2 (.shr { basic := .u, width := .w32 }) b (.const 31)))
      (.const 1) => isNmMulHi a && isNmMulHi b
  | _ => false

private def isNmEvenTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) a
      (.app2 (.ibin .and { basic := .b, width := .w32 }) b (.const 1)) =>
    isNmTerm a && isNmTerm b
  | _ => false

private def isTwoKTerm : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 2) => true
  | _ => false

private def isRemKTerm : SymTerm → Bool
  | .app2 (.ibin .sub { basic := .s, width := .w32 }) a b => isNmEvenTerm a && isTwoKTerm b
  | _ => false

private def isR38PostTerm : SymTerm → Bool
  | .app2 (.ibin .mulLo { basic := .s, width := .w32 })
      (.app2 (.ibin .sub { basic := .s, width := .w32 }) a (.const 2))
      (.const 10240) => isNmEvenTerm a
  | _ => false

private def isGe81Pc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
      (.var (.param 0 .w32)) (.const 81)) => true
  | _ => false

private def isNmOddPc : SymTerm → Bool
  | .app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
      (.app2 (.ibin .and { basic := .b, width := .w32 }) nm (.const 1)) (.const 0)) =>
    isNmTerm nm
  | _ => false

private def isPostSelp : SymTerm → Bool
  | .app3 .selp
      (.app2 (.setp .lt { basic := .s, width := .w32 }) (.var (.param 0 .w32)) (.const 81))
      (.const 0)
      (.app2 (.ibin .add { basic := .s, width := .w32 }) r (.const 20480)) =>
    isR38PostTerm r
  | _ => false

private def isPostIdxTerm : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w32 }) s (.const 5120) => isPostSelp s
  | t => isPostSelp t

private def isHeadBatchSumZY : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ))))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY)))) => true
  | _ => false

private def isHeadBatchSumYZ : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 88 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidY))))
      (.app2 (.ibin .mulLo { basic := .s, width := .w64 })
        (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (.var (.sreg .ctaidZ)))) => true
  | _ => false

private def isPostDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb
          (.app1 (.cvt true .w32 true .w64 .w64) idx))
        (.const 2)) => isHeadBatchSumZY hb && isPostIdxTerm idx
  | _ => false

private def isLoopDqAddr : SymTerm → Bool
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.var (.param 64 .w64))
      (.app2 (.shl { basic := .b, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          hb
          (.app1 (.cvt true .w32 true .w64 .w64)
            (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) tk (.const 10240))))
        (.const 2)) => isHeadBatchSumZY hb && isTwoKTerm tk
  | .app2 (.ibin .add { basic := .s, width := .w64 })
      (.app2 (.ibin .add { basic := .s, width := .w64 })
        (.app2 (.ibin .add { basic := .s, width := .w64 })
          (.var (.param 64 .w64))
          (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
        (.const c))
      (.app2 (.mulWide { basic := .s, width := .w32 })
        (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
        (.const 4)) =>
    isHeadBatchSumYZ hb && (c == 20480 || c == 40960 || c == 61440)
  | _ => false

private def checkLoadOnly : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def checkTopOp : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | .store _ _ (.const 1216) cs _ => cs.length == 4
  | .store _ _ (.const 1408) cs _ => cs.length == 4
  | .memStore _ (_ :: pc1 :: _) addr .w32 5120 => isNmOddPc pc1 && isPostDqAddr addr
  | _ => false

private def checkL1178Op : SymTmaOp → Bool
  | .memStore _ _ addr .w32 5120 => isLoopDqAddr addr
  | _ => false

private def checkL1752 : SymLoopVCExt → Bool
  | .mk 1752 0 [] _ _ [] _ _ false ops [] [] => ops.all checkLoadOnly
  | _ => false

private def checkL1178 : SymLoopVCExt → Bool
  | .mkPost 1178 1 [] (epc0 :: _) entryRegs
      [((3, 6854), .var (.iter 1)), ((3, 6855), tTwo), ((3, 6856), tRem)]
      bodyRegs
      (.app2 (.setp .ne { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) rCond (.const 4294967294))
        (.const 0))
      false ops [] [] [((3, 5617), tPost)] =>
    isGe81Pc epc0 && isTwoKTerm tTwo && isRemKTerm tRem && isRemKTerm rCond && isR38PostTerm tPost &&
    (match entryRegs.get (.bits .w32) 6854 with | .const 0 => true | _ => false) &&
    (match entryRegs.get (.bits .w32) 6855 with | .const 0 => true | _ => false) &&
    isNmEvenTerm (entryRegs.get (.bits .w32) 6856) &&
    (match bodyRegs.get (.bits .w32) 6854 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 1) => true
     | _ => false) &&
    (match bodyRegs.get (.bits .w32) 6855 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) t (.const 2) => isTwoKTerm t
     | _ => false) &&
    (match bodyRegs.get (.bits .w32) 6856 with
     | .app2 (.ibin .add { basic := .s, width := .w32 }) r (.const 4294967294) => isRemKTerm r
     | _ => false) &&
    (match bodyRegs.get (.bits .w32) 5617 with
     | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) t (.const 10240) => isTwoKTerm t
     | _ => false) &&
    ops.all checkL1178Op
  | _ => false

private def checkOut : Bool :=
  match fpExecStmtExt adList loopHints [] [] [] FpTree.empty [] 0 body with
  | some out =>
    out.exited && out.roLoads.isEmpty && out.shfls.isEmpty &&
    out.ops.all checkTopOp &&
    match out.loops with
    | [vc0, vc1] => checkL1752 vc0 && checkL1178 vc1
    | _ => false
  | none => false

set_option maxHeartbeats 1600000 in
private theorem checkOut_eq : checkOut = true := by rfl

private theorem checkL1752_elim {vc : SymLoopVCExt} (h : checkL1752 vc = true) :
    ∃ epc er br c ops,
      vc = .mk 1752 0 [] epc er [] br c false ops [] [] ∧
      (∀ op ∈ ops, checkLoadOnly op = true) := by
  unfold checkL1752 at h; split at h
  · simp only [List.all_eq_true] at h
    exact ⟨_, _, _, _, _, rfl, h⟩
  · cases h

private theorem checkL1178_elim {vc : SymLoopVCExt} (h : checkL1178 vc = true) :
    ∃ epc0 epcTail entryRegs tTwo tRem bodyRegs rCond ops tPost,
      vc = .mkPost 1178 1 [] (epc0 :: epcTail) entryRegs
             [((3, 6854), .var (.iter 1)), ((3, 6855), tTwo), ((3, 6856), tRem)]
             bodyRegs
             (.app2 (.setp .ne { basic := .s, width := .w32 })
               (.app2 (.ibin .add { basic := .s, width := .w32 }) rCond (.const 4294967294))
               (.const 0))
             false ops [] [] [((3, 5617), tPost)] ∧
      isGe81Pc epc0 = true ∧ isTwoKTerm tTwo = true ∧ isRemKTerm tRem = true ∧
      isRemKTerm rCond = true ∧ isR38PostTerm tPost = true ∧
      (match entryRegs.get (.bits .w32) 6854 with | .const 0 => true | _ => false) = true ∧
      (match entryRegs.get (.bits .w32) 6855 with | .const 0 => true | _ => false) = true ∧
      isNmEvenTerm (entryRegs.get (.bits .w32) 6856) = true ∧
      (match bodyRegs.get (.bits .w32) 6854 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 1) => true
       | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 6855 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) t (.const 2) => isTwoKTerm t
       | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 6856 with
       | .app2 (.ibin .add { basic := .s, width := .w32 }) r (.const 4294967294) => isRemKTerm r
       | _ => false) = true ∧
      (match bodyRegs.get (.bits .w32) 5617 with
       | .app2 (.ibin .mulLo { basic := .s, width := .w32 }) t (.const 10240) => isTwoKTerm t
       | _ => false) = true ∧
      (∀ op ∈ ops, checkL1178Op op = true) := by
  unfold checkL1178 at h; split at h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨_, _, _, _, _, _, _, _, _, rfl,
      h.1.1.1.1.1.1.1.1.1.1.1.1,
      h.1.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.1.2,
      h.1.1.1.1.1.1.2,
      h.1.1.1.1.1.2,
      h.1.1.1.1.2,
      h.1.1.1.2,
      h.1.1.2,
      h.1.2,
      h.2⟩
  · cases h

/-! ## 2. Arithmetic & 4D TMA Place Lemmas -/

private theorem magic_div80_exact {n : ℤ} (hn0 : 0 ≤ n) (hn : n < 2 ^ 31) :
    let hi : ℤ := (n * 1717986919) / 2 ^ 32
    hi / 32 + hi / 2 ^ 31 = n / 80 := by
  dsimp only
  set q := n / 80
  set r := n % 80
  have hqr : n = 80 * q + r := by omega
  have hq : 0 ≤ q ∧ q ≤ 26843545 := by omega
  have hr : 0 ≤ r ∧ r < 80 := by omega
  have hmul : n * 1717986919 = 32 * 2 ^ 32 * q + (48 * q + r * 1717986919) := by
    rw [hqr]; ring
  have hrem0 : 0 ≤ 48 * q + r * 1717986919 := by nlinarith
  have hrem1 : 48 * q + r * 1717986919 < 32 * 2 ^ 32 := by nlinarith
  have hhi0 : 32 * q ≤ (n * 1717986919) / 2 ^ 32 := by rw [hmul]; omega
  have hhi1 : (n * 1717986919) / 2 ^ 32 < 32 * (q + 1) := by rw [hmul]; omega
  have hd1 : ((n * 1717986919) / 2 ^ 32) / 32 = q := by omega
  have hd2 : ((n * 1717986919) / 2 ^ 32) / 2 ^ 31 = 0 := by omega
  rw [hd1, hd2]; omega

private theorem place_fst_eq_4d {m : TensorMap} {d0 d1 d2 d3 s0 s1 s2 b0 b1 b2 b3 : Nat}
    {x0 x1 x2 x3 : Int} {src : Addr} {i : Nat} {a : Addr}
    (hdims : m.dims = [d0, d1, d2, d3]) (hstr : m.strides = [s0, s1, s2])
    (hbox : m.box = [b0, b1, b2, b3])
    (hpl : (m.place [x0, x1, x2, x3] src i).1 = some a) :
    0 ≤ x0 + (i % b0 : Nat) ∧ x0 + (i % b0 : Nat) < d0 ∧
    0 ≤ x1 + (i / b0 % b1 : Nat) ∧ x1 + (i / b0 % b1 : Nat) < d1 ∧
    0 ≤ x2 + (i / b0 / b1 % b2 : Nat) ∧ x2 + (i / b0 / b1 % b2 : Nat) < d2 ∧
    0 ≤ x3 + (i / b0 / b1 / b2 % b3 : Nat) ∧ x3 + (i / b0 / b1 / b2 % b3 : Nat) < d3 ∧
    a = m.base + (x0 + (i % b0 : Nat)).toNat * m.elem.bytes +
        ((x1 + (i / b0 % b1 : Nat)).toNat * s0 +
         (x2 + (i / b0 / b1 % b2 : Nat)).toNat * s1 +
         (x3 + (i / b0 / b1 / b2 % b3 : Nat)).toNat * s2) := by
  simp only [TensorMap.place, TensorMap.unflatten, TensorMap.gaddr?, hdims, hstr, hbox,
    List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.length_cons, List.length_nil,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
    List.headD_cons, List.drop_succ_cons, List.drop_zero, zero_add] at hpl
  split_ifs at hpl with hcond
  injection hpl with ha
  rcases hcond with ⟨_, ⟨h0l, h0h⟩, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩, ⟨h3l, h3h⟩⟩
  exact ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, ha.symm⟩

private theorem tma4_addr_even (base c0 c1 c2 c3 s0 s1 s2 : Nat)
    (hb : base % 16 = 0) (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0) :
    (base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2)) % 2 = 0 := by
  have h0 : s0 % 2 = 0 := by omega
  have h1 : s1 % 2 = 0 := by omega
  have h2 : s2 % 2 = 0 := by omega
  have hbase : base % 2 = 0 := by omega
  have hm0 : (c1 * s0) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
  have hm1 : (c2 * s1) % 2 = 0 := by rw [Nat.mul_mod, h1]; simp
  have hm2 : (c3 * s2) % 2 = 0 := by rw [Nat.mul_mod, h2]; simp
  omega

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

private theorem bitsOf_w32_and_one {x : ℤ} (h0 : 0 ≤ x) (hlt : x < 2 ^ 32) :
    ((bitsOf .w32 x &&& bitsOf .w32 1 : ℕ) : ℤ) = x % 2 := by
  have hx : bitsOf .w32 x = x.toNat := by
    unfold bitsOf; simp only [Width.bits]
    rw [Int.emod_eq_of_lt h0 hlt]
  have h1 : bitsOf .w32 1 = 1 := by decide
  rw [hx, h1, Nat.and_one_is_mod]
  have hxn : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
  omega

private theorem toSigned_w32_neg2 : toSigned .w32 4294967294 = -2 := by decide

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

private theorem eval_tmap_dim {L : Launch 𝕜} {M₀ : Mem 𝕜} {name full : String} {off : Nat} {k : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m)
    (hfull : (Layout.Expr.get (Layout.Expr.var (name ++ ".dim")) (Layout.Expr.lit k)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name off (.dim k) (.int .w32 false))) :
    eval binding params L M₀ ((Layout.Expr.var (name ++ ".dim")).get (Layout.Expr.lit k)) =
      (m.dims[k]?).map (fun x : ℕ => SrcValue.int (x : ℤ)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var (name ++ ".dim")).get (Layout.Expr.lit (k : ℤ))) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, Option.bind_eq_bind, Option.bind_some,
    Option.map_eq_map, ite_true]
  cases m.dims[k]? <;> rfl

private structure ConcretePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hB_pos     : 0 < sz.B
  hHk_pos    : 0 < sz.Hk
  hG_eq1     : sz.G = 1
  hgx        : L.nctaid.x = sz.NN
  hgy        : L.nctaid.y = sz.Hk
  hgz        : L.nctaid.z = sz.B
  hload_0    : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_64   : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_88   : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hload_96   : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hint_64    : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hint_88    : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hint_96    : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hp64_rng   : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ Width.w64.bits
  hp88_rng   : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ Width.w64.bits
  hp96_rng   : 0 ≤ paramInt L 96 .w64 ∧ paramInt L 96 .w64 < 2 ^ Width.w64.bits
  hseqq_eq   : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32
  hseqq_pos  : 0 < paramInt L 0 .w32
  hseqq_le   : paramInt L 0 .w32 ≤ 1048576
  hseqk_eq   : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hNM_eq     : (sz.NM : ℤ) = (paramInt L 0 .w32 + 79) / 80
  hshQacc    : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80 * 128) ∧
               (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
               (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  htmdK      : ∃ m s0 s1 s2,
                 TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                 m.box = [64, 128, 1, 1]
  htmdV      : ∃ m s0 s1 s2,
                 TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                 m.box = [64, 128, 1, 1]

private theorem extract_pre_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    ConcretePreFacts L sz := by
  have p0   := cuda_param_facts hC "mainloop.shape_Q[0]" 0 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p64  := cuda_param_facts hC "mainloop.mdQaccum" 64 (.pointer (.float .fp32)) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p88  := cuda_param_facts hC "mainloop.stride_dQaccum[1]" 88 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p96  := cuda_param_facts hC "mainloop.stride_dQaccum[2]" 96 (.int .w64 true) .w64 (by structural_binding_eq) rfl (fun _ h => by cases h)
  have p104 := cuda_param_facts hC "mainloop.qhead_per_khead_divmod.divisor" 104 (.int .w32 true) .w32 (by structural_binding_eq) rfl (fun _ h => by cases h)
  rcases hpre.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, _⟩
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hq, _hk, _hv, hv_seqq, hv_seqk, _hsc, _hscl2, _hscap, _hwl, _hwr,
    _hdo, _hlse, _hdpsum, _hdqacc, _hdkacc, _hdvacc, _hdk, _hdv,
    _hsemq, _hsemkv, hv_pos, _htile, _hvarlen, _hcausal,
    hv_B, hv_Hk, hv_G, hv_D, hv_Dv, hv_NM, hv_NN,
    hv_shapes, _hdkvacc_sh, hv_dkv_sh, hv_epout, _halign, hv_tma_dkv, _hv_tma_in, _hv_dle,
    _hfdm1, _hfdm2, _hfdm3, _hhw, _hsched, _hfdm4, _hscb, hv_g, _hblk⟩
  clear _hq _hk _hv _hsc _hscl2 _hscap _hwl _hwr _hdo _hlse _hdpsum _hdqacc _hdkacc _hdvacc
    _hdk _hdv _hsemq _hsemkv _htile _hvarlen _hcausal _hdkvacc_sh _halign _hv_tma_in _hv_dle
    _hfdm1 _hfdm2 _hfdm3 _hhw _hsched _hfdm4 _hscb _hblk
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_pos hv_g hv_shapes hv_dkv_sh hv_epout hv_tma_dkv
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_pos hv_g hv_shapes hv_dkv_sh hv_epout hv_tma_dkv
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
    p0.2.1, p104.2.1]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_g
  obtain ⟨r992, hr992, hs992⟩ := opt_map_signed_eq_int hv_B
  obtain ⟨r24, hr24, hs24⟩ := opt_map_signed_eq_int hv_Hk
  obtain ⟨r4, hr4, hs4⟩ := opt_map_signed_eq_int hv_D
  obtain ⟨r36, hr36, hs36⟩ := opt_map_signed_eq_int hv_Dv
  have hG_s : signedBits .w32 (paramInt L 104 .w32) = (sz.G : ℤ) := hv_G
  simp only [hr992, hr24, hr4, hr36, hs992, hs24, hs4, hs36, Option.map_some, Option.bind_eq_bind, Option.bind_some,
    Option.some.injEq, SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false,
    or_false, ne_eq, not_true_eq_false, ite_true, ite_false] at hv_g hv_NN hv_NM
  simp only [ite_true] at hv_pos
  structural_split_ands hv_pos => [hpos0, hpos1, hpos2, hpos3]
  have ev_lit0 : eval binding params L M₀ (Layout.Expr.lit 0) = some (.int 0) := rfl
  have ev_Q0_raw : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 0)) =
      some (.int (signedBits .w32 (paramInt L 0 .w32))) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p0.2.1, Option.map_some]
  have ev_Q1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 1)) =
      some (.int (sz.D : ℤ)) := by
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr4, Option.map_some, hs4]
  have ev_V1 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_V").get (Layout.Expr.lit 1)) =
      some (.int (sz.Dv : ℤ)) := by
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr36, Option.map_some, hs36]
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
      hr992, Option.map_some, hs992]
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
      simp only [h12, Option.map_some, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
      subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
      split_ifs at hzv with hlt
      · exact ⟨r12, rfl, hlt⟩
      · omega
  have ⟨r16, hr16, hr16_pos⟩ : ∃ r16, MemRead.intAt? L.param 16 .w32 = some r16 ∧ 0 < signedBits .w32 r16 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hpos2
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.cmpOp, Spec.Lowering.intOp, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, SrcValue.toInt] at hv
    cases h16 : MemRead.intAt? L.param 16 .w32 with
    | none => simp [h16] at hv
    | some r16 =>
      simp only [h16, Option.map_some, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt, Option.some.injEq] at hv
      subst hv; simp only [SrcValue.toInt, Option.some.injEq] at hzv
      split_ifs at hzv with hlt
      · exact ⟨r16, rfl, hlt⟩
      · omega
  have hNM_eq : (sz.NM : ℤ) = (paramInt L 0 .w32 + 79) / 80 := by
    rw [hseqq_eq_raw] at hv_NM
    have htd : (paramInt L 0 .w32 + 80 - 1).tdiv 80 = (paramInt L 0 .w32 + 79) / 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hNN_eq_r16 : (sz.NN : ℤ) = (signedBits .w32 r16 + 127) / 128 := by
    simp only [hr16, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false] at hv_NN
    have htd : (signedBits .w32 r16 + 128 - 1).tdiv 128 = (signedBits .w32 r16 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hgx : L.nctaid.x = sz.NN := by
    have hgx' := hv_g.1
    simp only [hr16, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq, not_true_eq_false, ite_false] at hgx'
    have htd : (signedBits .w32 r16 + 128 - 1).tdiv 128 = (signedBits .w32 r16 + 127) / 128 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    split_ifs at hgx' with heq
    · omega
    · simp at hgx'
  have hgz : L.nctaid.z = sz.B := by
    have hgz' := hv_g.2.2
    split_ifs at hgz' with heq
    · omega
    · simp at hgz'
  simp only [ite_true] at hv_epout
  obtain ⟨hep1, _⟩ := loweredHolds_and_nz hv_epout
  have hptr_dK_nz : ∃ p, MemRead.intAt? L.param 1088 .w64 = some p ∧ p ≠ 0 := by
    obtain ⟨v, hv, z, hzv, hnz⟩ := hep1
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hv
    cases h1088 : MemRead.intAt? L.param 1088 .w64 with
    | none => simp [h1088, Option.bind_eq_bind] at hv; subst hv; simp [SrcValue.toInt] at hzv; omega
    | some p =>
      simp only [h1088, Option.map_some, Option.bind_eq_bind, Option.bind_some, SrcValue.toInt] at hv
      split_ifs at hv with hp
      · exact ⟨p, rfl, hp⟩
      · simp [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt] at hv; subst hv; simp [SrcValue.toInt] at hzv; omega
  obtain ⟨p_dK, hp_dK, hp_dK_nz⟩ := hptr_dK_nz
  have hdkv_cond : LoweredEvalNz binding params L M₀ (Layout.Expr.var "epilogue.ptr_dK") :=
    ⟨.pointer p_dK (.float .bf16), by
      simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
        String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
        Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_false, hp_dK, Option.map_some],
      p_dK, rfl, hp_dK_nz⟩
  have hvarlen_zero : eval binding params L M₀ (Layout.Expr.var "Varlen") = some (.int 0) := by
    simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt]
  have hv_dkv_sh' := loweredHolds_ite_nz hdkv_cond hv_dkv_sh
  have hv_tma_dkv' := loweredHolds_ite_zero hvarlen_zero (loweredHolds_ite_nz hdkv_cond hv_tma_dkv)
  clear hv_dkv_sh hv_tma_dkv hv_epout
  simp only [ite_true] at hv_dkv_sh' hv_tma_dkv' hv_shapes
  structural_split_ands hv_dkv_sh' => [hQ2_eq_K2, hshdK0, hshdK1, hshdK2, hshdK3, hshdV0, hshdV1, hshdV2, hshdV3]
  structural_split_ands hv_shapes => [hQ2_mul, hQ3_eq_B, _, _, _, _, _,
    _, _, _, _, hshLSE0, _, _, hshQacc0, hshQacc1, hshQacc2, _, _]
  obtain ⟨r8, hr8, hs8⟩ : ∃ r8, MemRead.intAt? L.param 8 .w32 = some r8 ∧ signedBits .w32 r8 = (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ2_eq_K2 ev_K2
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    exact intAt_signed_of_eq hva hza
  have ev_Q2 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 2)) =
      some (.int (sz.Hk : ℤ)) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr8, Option.map_some, hs8]
  have hG_eq1 : sz.G = 1 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hQ2_mul
    rw [ev_Q2] at hva; rcases Option.some.inj hva with rfl
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr24, p104.2.1, Option.map_some, hs24, hG_s] at hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have hmul : sz.Hk * 1 = sz.Hk * sz.G := by
      have h1 : (sz.Hk : ℤ) = (sz.Hk : ℤ) * (sz.G : ℤ) := by rw [← hza] at hzb; exact hzb.symm
      have h2 : (sz.Hk : ℤ) * 1 = (sz.Hk : ℤ) * (sz.G : ℤ) := by rw [mul_one]; exact h1
      exact_mod_cast h2
    exact (Nat.mul_left_cancel hHk_pos hmul).symm
  have hB_pos : 0 < sz.B := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ3_eq_B ev_B
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr12, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; omega
  have hgy : L.nctaid.y = sz.Hk := by
    have hgy' := hv_g.2.1
    simp only [hr8, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq, not_true_eq_false, ite_false, hs8] at hgy'
    split_ifs at hgy' with heq
    · omega
    · simp at hgy'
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
      some (.int (signedBits .w32 r16)) := by
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      hr16, Option.map_some]
  have hseqk_r16 : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = signedBits .w32 r16 := by
    intro b; have hb := hv_seqk ⟨b, ⟨⟩⟩
    dsimp (config := { instances := true }) only [Spec.TensorLayout.of, HasShape.shape, Option.map_none,
      Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq, Spec.Lowering.Tolerance.holds_none] at hb
    simp only [Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.absent_nat, Bool.false_eq_true, ite_false,
      Spec.Lowering.srcValue_nat, Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
      Spec.Layout.Expr.natCast_eq, Spec.Layout.Expr.ofNat_eq, Spec.Lowering.tensor_nil,
      Nat.cast_zero, ev_K0_raw, Option.some.injEq, SrcValue.int.injEq, reduceCtorEq,
      false_and, exists_false, or_false] at hb
    exact hb.symm
  have hseqk0_eq : (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) = signedBits .w32 r16 := hseqk_r16 ⟨0, hB_pos⟩
  have hseqq0_eq : (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ) = paramInt L 0 .w32 := hseqq_eq ⟨0, hB_pos⟩
  have hseqq_le : paramInt L 0 .w32 ≤ 1048576 := by have := (hsq_bound ⟨0, hB_pos⟩).2; omega
  have ev_K0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
      some (.int (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)) := by rw [ev_K0_raw, ← hseqk0_eq]
  obtain ⟨r904, hr904, hs904⟩ : ∃ r904, MemRead.intAt? L.param 904 .w32 = some r904 ∧
      signedBits .w32 r904 = (sz.NM : ℤ) * 80 := by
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
    have htd : (paramInt L 0 .w32 + 80 - 1).tdiv 80 = (paramInt L 0 .w32 + 79) / 80 := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza
    exact ⟨r, hr, by omega⟩
  have hshQacc0_eq : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 80 * 128) := by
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
  have hshQacc1_eq : (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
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
  have desc_of : ∀ (name : String) (off : Nat) (box : List Nat),
      (∃ td, (name, td) ∈ tensorDescs ∧ td.box = box) →
      ∀ ptxName, ptxName = ptxParam0.name → binding name = some (.tensorMap ptxName off .base (.pointer (.float .bf16))) →
      ∃ m, L.tmaps off = some m ∧ m.elem = .w16 ∧ m.box = box := by
    intro name off box ⟨td, hmem, htd⟩ ptxName hpn hbind
    obtain ⟨m, hm, helem, hbox, _⟩ := hdescs (name, td) hmem ptxName off (.float .bf16) hbind ptxParam0 hp0_mem hpn.symm
    rw [hp0_off, Nat.zero_add] at hm
    simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16, Option.some.injEq] at helem
    exact ⟨m, hm, helem.symm, hbox.trans htd⟩
  structural_split_ands hv_tma_dkv' => [_, _, _, _, _, _, _, _, tdK0, tdK1, tdK2, tdK3, tdV0, tdV1, tdV2, tdV3]
  have htmdK : ∃ m s0 s1 s2,
      TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧ m.box = [64, 128, 1, 1] := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dK" 1216 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdK0 hshdK1 ev0 ev_Q1) (tmap_dim_of_eq2 tdK1 hshdK0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdK2 hshdK2 ev2 ev_Q2) (tmap_dim_of_eq2 tdK3 hshdK3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf, hbox⟩
  have htmdV : ∃ m s0 s1 s2,
      TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧ m.box = [64, 128, 1, 1] := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dV" 1408 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdV0 hshdV1 ev0 ev_V1) (tmap_dim_of_eq2 tdV1 hshdV0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdV2 hshdV2 ev2 ev_Q2) (tmap_dim_of_eq2 tdV3 hshdV3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf, hbox⟩
  exact {
    hB_pos, hHk_pos, hG_eq1, hgx, hgy, hgz
    hload_0 := p0.1, hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1
    hp64_rng := p64.2.2, hp88_rng := p88.2.2, hp96_rng := p96.2.2
    hseqq_eq, hseqq_pos, hseqq_le
    hseqk_eq := fun b => by rw [hseqk_r16 b, hseqk0_eq]
    hNM_eq
    hshQacc := ⟨hshQacc0_eq, hshQacc1_eq, hshQacc2_eq⟩
    htmdK, htmdV
  }

private theorem dq_accum_buffer_dims {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    bufferDims binding params L "mainloop.mdQaccum" =
      some [((sz.NM : ℤ) * 80 * 128, 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 88 .w64)),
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

private theorem dq_accum_srcVar {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz) :
    srcVar binding params L "mainloop.mdQaccum" = some (.pointer (paramInt L 64 .w64) (.float .fp32)) := by
  simp only [reduceSrcVarFast, srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
    Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd,
    Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
    Option.bind_eq_bind, Option.bind_some, F.hint_64, Option.map_some, ite_false,
    Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat]

private theorem outputBufferCell_dq_accum {L : Launch 𝕜} {sz : Sizes} (F : ConcretePreFacts L sz)
    {lin h b : ℤ}
    (hlin : 0 ≤ lin ∧ lin < (sz.NM : ℤ) * 10240)
    (hh : 0 ≤ h ∧ h < (sz.Hk : ℤ))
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

private theorem outputBufferCell_inMem {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (hobp : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {p : ℤ} {w : Width}
    (hbc : OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w) :
    0 ≤ p ∧ p + (w.bytes : ℤ) ≤ 2 ^ 64 := by
  rcases hbc with ⟨layout, hlay, view, hv, hcell⟩
  obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hv
  exact ((hobp layout hlay k layout.outputs[k] (List.getElem?_eq_getElem hk_lt)).1 p w hcell).1

private theorem outputCell_dK {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    {m : TensorMap} {s0 s1 s2 : Nat}
    (htf : TMap4FactsW L .w16 1216 sz.D (sz.seqlen_k ⟨0, F.hB_pos⟩) sz.Hk sz.B m s0 s1 s2)
    {b j g d : Nat}
    (hb : b < sz.B) (hj : j < sz.seqlen_k ⟨b, hb⟩) (hg : g < sz.Hk) (hd : d < sz.D) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      ((m.base : ℤ) + ((b : ℤ) * ((s2 : ℤ) / 2) + (j : ℤ) * ((s0 : ℤ) / 2) +
        (g : ℤ) * ((s1 : ℤ) / 2) + (d : ℤ)) * 2) .w16 := by
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, hj⟩, ⟨g, hg⟩, ⟨d, hd⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    htf.htmap, htf.hstr, List.getElem?_cons_zero, List.getElem?_cons_succ, htf.helem,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul, Spec.Lowering.SrcValue.toInt,
    Width.bytes, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16,
    Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false, Option.some.injEq, SrcValue.pointer.injEq, and_true,
    Int.natCast_ediv]

private theorem outputCell_dV {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L sz)
    {m : TensorMap} {s0 s1 s2 : Nat}
    (htf : TMap4FactsW L .w16 1408 sz.Dv (sz.seqlen_k ⟨0, F.hB_pos⟩) sz.Hk sz.B m s0 s1 s2)
    {b j g d : Nat}
    (hb : b < sz.B) (hj : j < sz.seqlen_k ⟨b, hb⟩) (hg : g < sz.Hk) (hd : d < sz.Dv) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      ((m.base : ℤ) + ((b : ℤ) * ((s2 : ℤ) / 2) + (j : ℤ) * ((s0 : ℤ) / 2) +
        (g : ℤ) * ((s1 : ℤ) / 2) + (d : ℤ)) * 2) .w16 := by
  dsimp only [OutputCell, MemSpec.of, memSpec, FlashAttnBwdSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, hj⟩, ⟨g, hg⟩, ⟨d, hd⟩, ⟨⟩⟩, .float .bf16, ?_, rfl⟩
  dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withBox, Spec.TensorLayout.withTolerance, Spec.TensorLayout.of,
    HasShape.shape, Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at, cast_eq]
  simp only [Spec.Layout.Expr.getElem_nat_eq, Spec.Layout.Expr.add_eq, Spec.Layout.Expr.mul_eq,
    Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    expr_get_lit1, expr_get_lit2, expr_get_lit3, String.reduceAppend,
    Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
    String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Int.reduceAdd,
    htf.htmap, htf.hstr, List.getElem?_cons_zero, List.getElem?_cons_succ, htf.helem,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.mul, Spec.Lowering.SrcValue.toInt,
    Width.bytes, Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16,
    Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false, Option.some.injEq, SrcValue.pointer.injEq, and_true,
    Int.natCast_ediv]

/-- Global write predicate: every global store targets either a 16-bit `dK`/`dV` output cell
or a 32-bit `dQaccum` output buffer cell for all valid spec inputs. -/
private def AllowedWrite (L : Launch 𝕜) (M₀ : Mem 𝕜) (a : Addr) (w : Width) : Prop :=
  (w = .w16 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (a : ℤ) .w16) ∨
  (w = .w32 ∧ ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (a : ℤ) .w32)

/-! ## 4. Symbolic Term Evaluation Lemmas -/

private theorem eval_isNmMulHi {env : Var → Option ℤ} {p0 : ℤ}
    (hp0 : env (.param 0 .w32) = some p0) (h0 : 0 < p0) (hle : p0 ≤ 1048576)
    {t : SymTerm} (ht : isNmMulHi t = true) :
    t.eval env = some ((p0 + 79) * 1717986919 / 2 ^ 32) := by
  unfold isNmMulHi at ht; split at ht
  · simp only [SymTerm.eval, hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ p0) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 79) (by omega)]
    have h79 : (p0 + 79) % 2 ^ Width.w32.bits = p0 + 79 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [h79, toSigned_w32_eq (by omega : (0 : ℤ) ≤ p0 + 79) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1717986919) (by omega)]
    have hprod : 0 ≤ (p0 + 79) * 1717986919 ∧ (p0 + 79) * 1717986919 < 2 ^ 31 * 2 ^ 32 :=
      ⟨by nlinarith, by nlinarith⟩
    have hq_lo : 0 ≤ (p0 + 79) * 1717986919 / 2 ^ 32 := Int.ediv_nonneg hprod.1 (by norm_num)
    have hq_hi : (p0 + 79) * 1717986919 / 2 ^ 32 < 2 ^ 31 := Int.ediv_lt_of_lt_mul (by norm_num) hprod.2
    simp only [Width.bits, Option.some.injEq]
    exact Int.emod_eq_of_lt hq_lo (by omega)
  · cases ht

private theorem eval_isNmTerm {env : Var → Option ℤ} {p0 nm : ℤ}
    (hp0 : env (.param 0 .w32) = some p0) (h0 : 0 < p0) (hle : p0 ≤ 1048576)
    (hnm : nm = (p0 + 79) / 80)
    {t : SymTerm} (ht : isNmTerm t = true) :
    t.eval env = some nm := by
  unfold isNmTerm at ht; split at ht
  · next a b =>
    simp only [Bool.and_eq_true] at ht
    have ha := eval_isNmMulHi hp0 h0 hle ht.1
    have hb := eval_isNmMulHi hp0 h0 hle ht.2
    have hmd := magic_div80_exact (n := p0 + 79) (by omega) (by omega)
    dsimp only at hmd
    have hprod : 0 ≤ (p0 + 79) * 1717986919 ∧ (p0 + 79) * 1717986919 < 2 ^ 31 * 2 ^ 32 :=
      ⟨by nlinarith, by nlinarith⟩
    have hhi_lo : 0 ≤ (p0 + 79) * 1717986919 / 2 ^ 32 := Int.ediv_nonneg hprod.1 (by norm_num)
    have hhi_hi : (p0 + 79) * 1717986919 / 2 ^ 32 < 2 ^ 31 := Int.ediv_lt_of_lt_mul (by norm_num) hprod.2
    simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, reduceCtorEq, toSigned_w32_eq hhi_lo hhi_hi]
    have hsh1_eq : ((p0 + 79) * 1717986919 / 2 ^ 32 / (2 : ℤ) ^ min (Int.toNat 5) Width.w32.bits) % 2 ^ Width.w32.bits =
        (p0 + 79) * 1717986919 / 2 ^ 32 / 32 := by
      have h5 : (2 : ℤ) ^ min (Int.toNat 5) Width.w32.bits = 32 := by decide
      rw [h5]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    have hsh2_eq : ((p0 + 79) * 1717986919 / 2 ^ 32 / (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits) % 2 ^ Width.w32.bits =
        (p0 + 79) * 1717986919 / 2 ^ 32 / 2 ^ 31 := by
      have h31 : (2 : ℤ) ^ min (Int.toNat 31) Width.w32.bits = 2 ^ 31 := by decide
      rw [h31]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [hsh1_eq, hsh2_eq,
      toSigned_w32_eq (x := (p0 + 79) * 1717986919 / 2 ^ 32 / 32) (by omega) (by omega),
      toSigned_w32_eq (x := (p0 + 79) * 1717986919 / 2 ^ 32 / 2 ^ 31) (by omega) (by omega),
      hmd, ← hnm]
    have hnm_lo : 0 ≤ nm := by omega
    have hnm_hi : nm < 2 ^ 31 := by omega
    have hnm_m : nm % 2 ^ Width.w32.bits = nm := Int.emod_eq_of_lt hnm_lo (by simp [Width.bits]; omega)
    rw [hnm_m, toSigned_w32_eq hnm_lo hnm_hi, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega)]
    rw [show max nm 1 = nm by omega, hnm_m]
  · cases ht

private theorem eval_isNmEvenTerm {env : Var → Option ℤ} {p0 nm : ℤ}
    (hp0 : env (.param 0 .w32) = some p0) (h0 : 0 < p0) (hle : p0 ≤ 1048576)
    (hnm : nm = (p0 + 79) / 80)
    {t : SymTerm} (ht : isNmEvenTerm t = true) :
    t.eval env = some (nm - nm % 2) := by
  unfold isNmEvenTerm at ht; split at ht
  · next a b =>
    simp only [Bool.and_eq_true] at ht
    have ha := eval_isNmTerm hp0 h0 hle hnm ht.1
    have hb := eval_isNmTerm hp0 h0 hle hnm ht.2
    have hnm_lo : 0 ≤ nm := by omega
    have hnm_lt31 : nm < 2 ^ 31 := by omega
    simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, reduceCtorEq, bitsOf_w32_and_one hnm_lo (by omega)]
    have hmod_m : (nm % 2) % 2 ^ Width.w32.bits = nm % 2 := Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [hmod_m, toSigned_w32_eq hnm_lo hnm_lt31, toSigned_w32_eq (by omega) (by omega)]
    congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · cases ht

private theorem eval_isR38PostTerm {env : Var → Option ℤ} {p0 nm : ℤ}
    (hp0 : env (.param 0 .w32) = some p0) (h0 : 0 < p0) (hle : p0 ≤ 1048576)
    (hnm : nm = (p0 + 79) / 80) (hge2 : 2 ≤ nm)
    {t : SymTerm} (ht : isR38PostTerm t = true) :
    t.eval env = some ((nm - nm % 2 - 2) * 10240) := by
  unfold isR38PostTerm at ht; split at ht
  · next a =>
    have ha := eval_isNmEvenTerm hp0 h0 hle hnm ht
    have hnm_le : nm ≤ 13108 := by omega
    simp only [SymTerm.eval, ha, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nm - nm % 2) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
    have hsub_m : (nm - nm % 2 - 2) % 2 ^ Width.w32.bits = nm - nm % 2 - 2 :=
      Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
    rw [hsub_m, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nm - nm % 2 - 2) (by omega),
      toSigned_w32_eq (by omega : (0 : ℤ) ≤ 10240) (by omega)]
    congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
  · cases ht

private theorem mul_add_mod64_signed (a b c d : ℤ) :
    (toSigned .w64 (toSigned .w64 a * toSigned .w64 (b % 2 ^ 64) % 2 ^ 64) +
     toSigned .w64 (toSigned .w64 c * toSigned .w64 (d % 2 ^ 64) % 2 ^ 64)) % 2 ^ 64 =
    (b * a + d * c) % 2 ^ 64 := by
  have hm : ∀ x y : ℤ, (toSigned .w64 x * toSigned .w64 (y % 2 ^ 64)) % 2 ^ 64 = (y * x) % 2 ^ 64 := fun x y => by
    rw [Int.mul_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, ← Int.mul_emod, mul_comm]
  rw [Int.add_emod, toSigned_w64_emod, toSigned_w64_emod, Int.emod_emod, Int.emod_emod, hm, hm, ← Int.add_emod]

private theorem eval_isHeadBatchSumZY {env : Var → Option ℤ} {p88 p96 cy cz : ℤ}
    (hp88 : env (.param 88 .w64) = some p88) (hp96 : env (.param 96 .w64) = some p96)
    (hcy : env (.sreg .ctaidY) = some cy) (hcz : env (.sreg .ctaidZ) = some cz)
    (hp88_r : 0 ≤ p88 ∧ p88 < 2 ^ 64) (hp96_r : 0 ≤ p96 ∧ p96 < 2 ^ 64)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    {t : SymTerm} (ht : isHeadBatchSumZY t = true) :
    t.eval env = some ((cz * p96 + cy * p88) % 2 ^ 64) := by
  unfold isHeadBatchSumZY at ht; split at ht
  · simp only [SymTerm.eval, hp88, hp96, hcy, hcz, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt hcz_r.1 (by simp [Width.bits]; omega : cz < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt hcy_r.1 (by simp [Width.bits]; omega : cy < 2 ^ Width.w32.bits),
      toSigned_w32_eq hcz_r.1 (by omega), toSigned_w32_eq hcy_r.1 (by omega)]
    congr 1
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    rw [hw64, Int.emod_emod, Int.emod_emod]
    exact mul_add_mod64_signed p96 cz p88 cy
  · cases ht

private theorem eval_isHeadBatchSumYZ {env : Var → Option ℤ} {p88 p96 cy cz : ℤ}
    (hp88 : env (.param 88 .w64) = some p88) (hp96 : env (.param 96 .w64) = some p96)
    (hcy : env (.sreg .ctaidY) = some cy) (hcz : env (.sreg .ctaidZ) = some cz)
    (hp88_r : 0 ≤ p88 ∧ p88 < 2 ^ 64) (hp96_r : 0 ≤ p96 ∧ p96 < 2 ^ 64)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    {t : SymTerm} (ht : isHeadBatchSumYZ t = true) :
    t.eval env = some ((cz * p96 + cy * p88) % 2 ^ 64) := by
  unfold isHeadBatchSumYZ at ht; split at ht
  · simp only [SymTerm.eval, hp88, hp96, hcy, hcz, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      Fn1.evalIn, Fn1.eval, Fn2.eval, IBin.eval, ITy.read,
      ↓reduceIte, ne_eq, not_true_eq_false, and_false,
      Int.emod_eq_of_lt hcz_r.1 (by simp [Width.bits]; omega : cz < 2 ^ Width.w32.bits),
      Int.emod_eq_of_lt hcy_r.1 (by simp [Width.bits]; omega : cy < 2 ^ Width.w32.bits),
      toSigned_w32_eq hcz_r.1 (by omega), toSigned_w32_eq hcy_r.1 (by omega)]
    congr 1
    have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
    rw [hw64, Int.emod_emod, Int.emod_emod, mul_add_mod64_signed p88 cy p96 cz, add_comm]
  · cases ht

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

private theorem add_shl2_c_mw_mod64 (p64 hb c k : ℤ)
    (hp64 : 0 ≤ p64 ∧ p64 < 2 ^ 64) (hc : 0 ≤ c ∧ c < 2 ^ 31) (hk : 0 ≤ k ∧ k * 20480 < 2 ^ 31) :
    ((Fn2.eval (.shl { basic := .b, width := .w64 }) (hb % 2 ^ 64) 2).bind fun vs =>
      (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) p64 vs).bind fun va =>
        (Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
          Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb ((k * 20480 * 4) % 2 ^ 64)) =
    some ((p64 + hb * 4 + c + k * 20480 * 4) % 2 ^ 64) := by
  simp only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, Option.some.injEq]
  have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
  have h4 : (2 : ℤ) ^ min (Int.toNat 2) Width.w64.bits = 4 := by decide
  rw [hw64, h4]
  simp only [Int.add_emod, Int.mul_emod, toSigned_w64_emod, Int.emod_emod]

private theorem dq_bulk_store_valid {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {cy cz baseLin : ℤ}
    (hcy : 0 ≤ cy ∧ cy < (sz₀.Hk : ℤ))
    (hcz : 0 ≤ cz ∧ cz < (sz₀.B : ℤ))
    (hbase : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240)
    {pZ : ℤ}
    (hpZ : pZ = (paramInt L 64 .w64 + (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) :
    ∀ j < 5120, AllowedWrite L M₀ (pZ.toNat + j * Width.w32.bytes) .w32 := by
  intro j hj
  have hjZ : (j : ℤ) < 5120 := by exact_mod_cast hj
  refine Or.inr ⟨rfl, fun sz' s' i' hpre' => ?_⟩
  have F' := extract_pre_facts hC hT hdescs hpre'
  have hobp' : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz') params binding stateViews L M₀ :=
    hpre_all sz' s' i' hpre'
  have hNM_eq : sz'.NM = sz₀.NM := by
    have h1 := F'.hNM_eq; have h2 := F₀.hNM_eq; omega
  have hHk_eq : sz'.Hk = sz₀.Hk := by
    have h1 := F'.hgy; have h2 := F₀.hgy; omega
  have hB_eq : sz'.B = sz₀.B := by
    have h1 := F'.hgz; have h2 := F₀.hgz; omega
  have hbc0 := outputBufferCell_dq_accum F'
    (lin := baseLin) (h := cy) (b := cz)
    ⟨hbase.1, by omega⟩ ⟨hcy.1, by omega⟩ ⟨hcz.1, by omega⟩
  have hmem0 := outputBufferCell_inMem hobp' hbc0
  have hw4 : Width.w32.bytes = 4 := rfl
  rw [hw4] at hmem0 ⊢
  set pBase : ℤ := paramInt L 64 .w64 + (cy * signedBits .w64 (paramInt L 88 .w64) +
      cz * signedBits .w64 (paramInt L 96 .w64) + baseLin) * 4
  have hpZ_eq : pZ = pBase := by
    rw [hpZ, ← mod64_signed64_stride_local 4 (paramInt L 64 .w64) (paramInt L 88 .w64) (paramInt L 96 .w64) cy cz baseLin]
    exact Int.emod_eq_of_lt hmem0.1 (by omega)
  have haddr_eq : ((pZ.toNat + j * 4 : Nat) : ℤ) =
      paramInt L 64 .w64 + (cy * signedBits .w64 (paramInt L 88 .w64) +
        cz * signedBits .w64 (paramInt L 96 .w64) + (baseLin + (j : ℤ))) * 4 := by
    rw [hpZ_eq]; push_cast
    rw [Int.toNat_of_nonneg hmem0.1]; dsimp only [pBase]; ring
  rw [haddr_eq]
  exact outputBufferCell_dq_accum F'
    (lin := baseLin + (j : ℤ)) (h := cy) (b := cz)
    ⟨by omega, by omega⟩ ⟨hcy.1, by omega⟩ ⟨hcz.1, by omega⟩

private theorem valid_top_op {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    (hcta_tmaps : Lcta.tmaps = L.tmaps)
    {env : Var → Option ℤ} {cy cz : ℤ}
    (hp0 : env (.param 0 .w32) = some (paramInt L 0 .w32))
    (hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64))
    (hp88 : env (.param 88 .w64) = some (paramInt L 88 .w64))
    (hp96 : env (.param 96 .w64) = some (paramInt L 96 .w64))
    (hcy_env : env (.sreg .ctaidY) = some cy)
    (hcz_env : env (.sreg .ctaidZ) = some cz)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    (hcy_Hk : 0 ≤ cy ∧ cy < (sz₀.Hk : ℤ)) (hcz_B : 0 ≤ cz ∧ cz < (sz₀.B : ℤ))
    {op : SymTmaOp} (hchk_op : checkTopOp op = true) :
    op.Valid env Lcta (AllowedWrite L M₀) (fun _ _ => True) := by
  unfold checkTopOp at hchk_op
  split at hchk_op
  · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
    split_ifs <;> intro _ _ _ _ <;> trivial
  · next s pc cs g4 =>
    have hcs4 : cs.length = 4 := by simpa using hchk_op
    intro _
    refine ⟨1216, rfl, fun xs hxs _ mK hmK _ _ => ?_⟩
    rw [hcta_tmaps] at hmK; change L.tmaps 1216 = some mK at hmK
    obtain ⟨m0, s0, s1, s2, htf0, hbox0⟩ := F₀.htmdK
    have hmeq : mK = m0 := Option.some.inj (hmK.symm.trans htf0.htmap)
    subst mK
    refine ⟨by rw [htf0.helem]; decide, fun idx _ a hpl => ?_⟩
    have hxs4 : xs.length = 4 := by omega
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs4
    have hp4 := place_fst_eq_4d htf0.hdims htf0.hstr hbox0 hpl
    have hbase16 : m0.base % 16 = 0 := hBase16 1216 m0 htf0.htmap
    have ha_even : a % m0.elem.bytes = 0 := by
      rw [htf0.helem]; change a % 2 = 0
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      exact tma4_addr_even m0.base _ _ _ _ s0 s1 s2 hbase16 htf0.hs0m htf0.hs1m htf0.hs2m
    refine ⟨Or.inl ⟨htf0.helem, fun sz' s' i' hpre' => ?_⟩, ha_even⟩
    have F' := extract_pre_facts hC hT hdescs hpre'
    obtain ⟨m', s0', s1', s2', htf', _⟩ := F'.htmdK
    have hmeq' : m' = m0 := Option.some.inj (htf'.htmap.symm.trans htf0.htmap)
    subst m'
    have hdeq : [sz'.D, sz'.seqlen_k ⟨0, F'.hB_pos⟩, sz'.Hk, sz'.B] =
        [sz₀.D, sz₀.seqlen_k ⟨0, F₀.hB_pos⟩, sz₀.Hk, sz₀.B] := htf'.hdims.symm.trans htf0.hdims
    have hseq : [s0', s1', s2'] = [s0, s1, s2] := htf'.hstr.symm.trans htf0.hstr
    simp only [List.cons.injEq, and_true] at hdeq hseq
    obtain ⟨hd_eq, hsk_eq, hhk_eq, hb_eq⟩ := hdeq
    obtain ⟨hs0e, hs1e, hs2e⟩ := hseq
    subst s0' s1' s2'
    set c0 := (x0 + ((idx % 64 : Nat) : ℤ)).toNat
    set c1 := (x1 + ((idx / 64 % 128 : Nat) : ℤ)).toNat
    set c2 := (x2 + ((idx / 64 / 128 % 1 : Nat) : ℤ)).toNat
    set c3 := (x3 + ((idx / 64 / 128 / 1 % 1 : Nat) : ℤ)).toNat
    have hc0 : c0 < sz'.D := by omega
    have hc3 : c3 < sz'.B := by omega
    have hc2 : c2 < sz'.Hk := by omega
    have hc1 : c1 < sz'.seqlen_k ⟨c3, hc3⟩ := by
      have := F'.hseqk_eq ⟨c3, hc3⟩; omega
    have hoc := outputCell_dK (M₀ := M₀) F' htf' hc3 hc1 hc2 hc0
    have ha_eq : (a : ℤ) = (m0.base : ℤ) + ((c3 : ℤ) * ((s2 : ℤ) / 2) +
        (c1 : ℤ) * ((s0 : ℤ) / 2) + (c2 : ℤ) * ((s1 : ℤ) / 2) + (c0 : ℤ)) * 2 := by
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      change ((m0.base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2) : Nat) : ℤ) = _
      push_cast
      have h0m : (s0 : ℤ) / 2 * 2 = (s0 : ℤ) := by have := htf0.hs0m; omega
      have h1m : (s1 : ℤ) / 2 * 2 = (s1 : ℤ) := by have := htf0.hs1m; omega
      have h2m : (s2 : ℤ) / 2 * 2 = (s2 : ℤ) := by have := htf0.hs2m; omega
      nlinarith
    rw [ha_eq]; exact hoc
  · next s pc cs g4 =>
    have hcs4 : cs.length = 4 := by simpa using hchk_op
    intro _
    refine ⟨1408, rfl, fun xs hxs _ mV hmV _ _ => ?_⟩
    rw [hcta_tmaps] at hmV; change L.tmaps 1408 = some mV at hmV
    obtain ⟨m0, s0, s1, s2, htf0, hbox0⟩ := F₀.htmdV
    have hmeq : mV = m0 := Option.some.inj (hmV.symm.trans htf0.htmap)
    subst mV
    refine ⟨by rw [htf0.helem]; decide, fun idx _ a hpl => ?_⟩
    have hxs4 : xs.length = 4 := by omega
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at hxs4
    have hp4 := place_fst_eq_4d htf0.hdims htf0.hstr hbox0 hpl
    have hbase16 : m0.base % 16 = 0 := hBase16 1408 m0 htf0.htmap
    have ha_even : a % m0.elem.bytes = 0 := by
      rw [htf0.helem]; change a % 2 = 0
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      exact tma4_addr_even m0.base _ _ _ _ s0 s1 s2 hbase16 htf0.hs0m htf0.hs1m htf0.hs2m
    refine ⟨Or.inl ⟨htf0.helem, fun sz' s' i' hpre' => ?_⟩, ha_even⟩
    have F' := extract_pre_facts hC hT hdescs hpre'
    obtain ⟨m', s0', s1', s2', htf', _⟩ := F'.htmdV
    have hmeq' : m' = m0 := Option.some.inj (htf'.htmap.symm.trans htf0.htmap)
    subst m'
    have hdeq : [sz'.Dv, sz'.seqlen_k ⟨0, F'.hB_pos⟩, sz'.Hk, sz'.B] =
        [sz₀.Dv, sz₀.seqlen_k ⟨0, F₀.hB_pos⟩, sz₀.Hk, sz₀.B] := htf'.hdims.symm.trans htf0.hdims
    have hseq : [s0', s1', s2'] = [s0, s1, s2] := htf'.hstr.symm.trans htf0.hstr
    simp only [List.cons.injEq, and_true] at hdeq hseq
    obtain ⟨hdv_eq, hsk_eq, hhk_eq, hb_eq⟩ := hdeq
    obtain ⟨hs0e, hs1e, hs2e⟩ := hseq
    subst s0' s1' s2'
    set c0 := (x0 + ((idx % 64 : Nat) : ℤ)).toNat
    set c1 := (x1 + ((idx / 64 % 128 : Nat) : ℤ)).toNat
    set c2 := (x2 + ((idx / 64 / 128 % 1 : Nat) : ℤ)).toNat
    set c3 := (x3 + ((idx / 64 / 128 / 1 % 1 : Nat) : ℤ)).toNat
    have hc0 : c0 < sz'.Dv := by omega
    have hc3 : c3 < sz'.B := by omega
    have hc2 : c2 < sz'.Hk := by omega
    have hc1 : c1 < sz'.seqlen_k ⟨c3, hc3⟩ := by
      have := F'.hseqk_eq ⟨c3, hc3⟩; omega
    have hoc := outputCell_dV (M₀ := M₀) F' htf' hc3 hc1 hc2 hc0
    have ha_eq : (a : ℤ) = (m0.base : ℤ) + ((c3 : ℤ) * ((s2 : ℤ) / 2) +
        (c1 : ℤ) * ((s0 : ℤ) / 2) + (c2 : ℤ) * ((s1 : ℤ) / 2) + (c0 : ℤ)) * 2 := by
      rw [hp4.2.2.2.2.2.2.2.2, htf0.helem]
      change ((m0.base + c0 * 2 + (c1 * s0 + c2 * s1 + c3 * s2) : Nat) : ℤ) = _
      push_cast
      have h0m : (s0 : ℤ) / 2 * 2 = (s0 : ℤ) := by have := htf0.hs0m; omega
      have h1m : (s1 : ℤ) / 2 * 2 = (s1 : ℤ) := by have := htf0.hs1m; omega
      have h2m : (s2 : ℤ) / 2 * 2 = (s2 : ℤ) := by have := htf0.hs2m; omega
      nlinarith
    rw [ha_eq]; exact hoc
  · next s pc0 pc1 pcTail addr =>
    simp only [Bool.and_eq_true] at hchk_op
    obtain ⟨hodd_chk, haddr_chk⟩ := hchk_op
    intro hpc
    have hpc1 : pc1.eval env ≠ some 0 := hpc pc1 (List.Mem.tail _ (List.Mem.head _))
    have hNM_odd : (sz₀.NM : ℤ) % 2 = 1 := by
      unfold isNmOddPc at hodd_chk; split at hodd_chk
      · next nmT =>
        have hnm_ev := eval_isNmTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq hodd_chk
        have hnm0 : 0 ≤ (sz₀.NM : ℤ) := Int.natCast_nonneg _
        have hnmlt : (sz₀.NM : ℤ) < 2 ^ 32 := by have := F₀.hseqq_le; have := F₀.hNM_eq; omega
        have hev : (SymTerm.app1 .pnot (.app2 (.setp .eq { basic := .s, width := .w32 })
            (.app2 (.ibin .and { basic := .b, width := .w32 }) nmT (.const 1)) (.const 0))).eval env =
            some (if (sz₀.NM : ℤ) % 2 = 0 then 0 else 1) := by
          simp only [SymTerm.eval, hnm_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval,
            Cmp.eval, ITy.read, Fn1.evalIn, Fn1.eval, ↓reduceIte, reduceCtorEq,
            bitsOf_w32_and_one hnm0 hnmlt]
          have hmod_m : ((sz₀.NM : ℤ) % 2) % 2 ^ Width.w32.bits = (sz₀.NM : ℤ) % 2 :=
            Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
          rw [hmod_m, toSigned_w32_eq (x := (sz₀.NM : ℤ) % 2) (by omega) (by omega),
            toSigned_w32_eq (x := 0) (by omega) (by omega)]
          by_cases heq0 : (sz₀.NM : ℤ) % 2 = 0 <;> simp [heq0]
        rw [hev] at hpc1
        by_cases heq0 : (sz₀.NM : ℤ) % 2 = 0
        · simp [heq0] at hpc1
        · omega
      · cases hodd_chk
    unfold isPostDqAddr at haddr_chk; split at haddr_chk
    · next hb idxT =>
      simp only [Bool.and_eq_true] at haddr_chk
      obtain ⟨hhb_chk, hidx_chk⟩ := haddr_chk
      have hhb_ev := eval_isHeadBatchSumZY hp88 hp96 hcy_env hcz_env F₀.hp88_rng F₀.hp96_rng hcy_r hcz_r hhb_chk
      have eval_selp : ∀ sT, isPostSelp sT = true →
          sT.eval env = some (((sz₀.NM : ℤ) - 1) * 10240) := by
        intro sT hsT
        unfold isPostSelp at hsT; split at hsT
        · next rT =>
          have hp0_lt31 : paramInt L 0 .w32 < 2 ^ 31 := by have := F₀.hseqq_le; omega
          have hp0_pos : 0 < paramInt L 0 .w32 := F₀.hseqq_pos
          by_cases hlt81 : paramInt L 0 .w32 < 81
          · have hNM1 : (sz₀.NM : ℤ) = 1 := by have := F₀.hNM_eq; omega
            have hr_ev : ∃ vr, rT.eval env = some vr := by
              unfold isR38PostTerm at hsT; split at hsT
              · next a =>
                have ha := eval_isNmEvenTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq hsT
                simp only [SymTerm.eval, ha, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read]
                exact ⟨_, rfl⟩
              · cases hsT
            obtain ⟨vr, hvr⟩ := hr_ev
            simp only [SymTerm.eval, hp0, hvr, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte,
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ paramInt L 0 .w32) hp0_lt31,
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 81) (by omega),
              hlt81, decide_true, hNM1]
            norm_num
          · have hNM_ge2 : 2 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; omega
            have hr_ev := eval_isR38PostTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq hNM_ge2 hsT
            have hNM_le : (sz₀.NM : ℤ) ≤ 13108 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
            have hr_nn : 0 ≤ ((sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2 - 2) * 10240 := by omega
            have hr_lt : ((sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2 - 2) * 10240 < 2 ^ 31 := by omega
            simp only [SymTerm.eval, hp0, hr_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some,
              Fn2.eval, Cmp.eval, IBin.eval, Fn3.eval, ITy.read, ↓reduceIte, Bool.false_eq_true, zero_ne_one,
              toSigned_w32_eq (x := paramInt L 0 .w32) (by omega) hp0_lt31,
              toSigned_w32_eq (x := 81) (by omega) (by omega),
              toSigned_w32_eq hr_nn hr_lt,
              toSigned_w32_eq (x := 20480) (by omega) (by omega),
              hlt81, decide_false]
            congr 1
            rw [show ((sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2 - 2) * 10240 + 20480 = ((sz₀.NM : ℤ) - 1) * 10240 by omega]
            have hw32 : (2 : ℤ) ^ Width.w32.bits = 2 ^ 32 := rfl
            rw [hw32]; exact Int.emod_eq_of_lt (by omega) (by omega)
        · cases hsT
      have hidx_cases : ∃ δ : ℤ, (δ = 0 ∨ δ = 5120) ∧
          idxT.eval env = some (((sz₀.NM : ℤ) - 1) * 10240 + δ) := by
        unfold isPostIdxTerm at hidx_chk; split at hidx_chk
        · next sT =>
          have hs := eval_selp sT hidx_chk
          refine ⟨5120, Or.inr rfl, ?_⟩
          have hNM_pos : 1 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; have := F₀.hseqq_pos; omega
          have hNM_le : (sz₀.NM : ℤ) ≤ 13108 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
          simp only [SymTerm.eval, hs, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read, ↓reduceIte,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((sz₀.NM : ℤ) - 1) * 10240) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 5120) (by omega)]
          congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · exact ⟨0, Or.inl rfl, by simpa using eval_selp _ hidx_chk⟩
      obtain ⟨δ, hδ, hidx_ev⟩ := hidx_cases
      set baseLin : ℤ := ((sz₀.NM : ℤ) - 1) * 10240 + δ
      have hbase_rng : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240 := by
        have hNM_pos : 1 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; have := F₀.hseqq_pos; omega
        rcases hδ with rfl | rfl <;> omega
      have hbase_lt31 : baseLin < 2 ^ 31 := by
        have hNM_le : (sz₀.NM : ℤ) ≤ 13108 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
        omega
      have haddr_ev :
          (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
            (.var (.param 64 .w64))
            (.app2 (.shl { basic := .b, width := .w64 })
              (.app2 (.ibin .add { basic := .s, width := .w64 })
                hb (.app1 (.cvt true .w32 true .w64 .w64) idxT))
              (.const 2))).eval env =
          some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 +
            cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
        have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
        have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
        have hstep := add_shl2_mod64 (paramInt L 64 .w64) (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64)
          baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
        simp only [SymTerm.eval, hp64, hhb_ev, hidx_ev, Option.bind_eq_bind, Option.bind_some, Option.bind_assoc,
          Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
          hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
        exact hstep
      refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
        hcy_Hk hcz_B hbase_rng rfl⟩
    · cases haddr_chk
  · cases hchk_op

private theorem valid_l1178 {L Lcta : Launch 𝕜} {M₀ : Mem 𝕜} {sz₀ : Sizes}
    {s₀ : BwdState 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    {i₀ : BatchBwdIn 𝕜 sz₀.B sz₀.Hk sz₀.G sz₀.D sz₀.Dv sz₀.seqlen_q sz₀.seqlen_k}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hdescs : DescsLaid params binding tensorDescs L)
    (hpre_all : ∀ sz s i,
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    (hpre₀ : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz₀) params binding L).pre s₀ i₀ M₀)
    (F₀ : ConcretePreFacts L sz₀)
    {env : Var → Option ℤ} {cy cz : ℤ}
    (hp0 : env (.param 0 .w32) = some (paramInt L 0 .w32))
    (hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64))
    (hp88 : env (.param 88 .w64) = some (paramInt L 88 .w64))
    (hp96 : env (.param 96 .w64) = some (paramInt L 96 .w64))
    (hcy_env : env (.sreg .ctaidY) = some cy)
    (hcz_env : env (.sreg .ctaidZ) = some cz)
    (hcy_r : 0 ≤ cy ∧ cy < 2 ^ 16) (hcz_r : 0 ≤ cz ∧ cz < 2 ^ 16)
    (hcy_Hk : 0 ≤ cy ∧ cy < (sz₀.Hk : ℤ)) (hcz_B : 0 ≤ cz ∧ cz < (sz₀.B : ℤ))
    {vc : SymLoopVCExt} (hvc_chk : checkL1178 vc = true) :
    vc.Valid env Lcta M₀ (AllowedWrite L M₀) (fun _ _ => True) := by
  obtain ⟨epc0, epcTail, entryRegs, tTwo, tRem, bodyRegs, rCond, ops1, tPost, rfl,
    hge81, htTwo, htRem, hrCond, htPost, he6854, he6855, he6856,
    hb6854, hb6855, hb6856, hb5617, hops1⟩ := checkL1178_elim hvc_chk
  unfold SymLoopVCExt.Valid; intro hpc_entry
  have hge81_val : 81 ≤ paramInt L 0 .w32 := by
    have h0 := hpc_entry epc0 List.mem_cons_self
    unfold isGe81Pc at hge81; split at hge81
    · have hev : (SymTerm.app1 .pnot (.app2 (.setp .lt { basic := .s, width := .w32 })
          (.var (.param 0 .w32)) (.const 81))).eval env =
          some (if paramInt L 0 .w32 < 81 then 0 else 1) := by
        have := F₀.hseqq_pos; have := F₀.hseqq_le
        simp only [SymTerm.eval, hp0, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, Cmp.eval, ITy.read,
          Fn1.evalIn, Fn1.eval, ↓reduceIte,
          toSigned_w32_eq (x := paramInt L 0 .w32) (by omega) (by omega),
          toSigned_w32_eq (x := 81) (by omega) (by omega)]
        by_cases hlt : paramInt L 0 .w32 < 81 <;> simp [hlt]
      rw [hev] at h0
      by_cases hlt : paramInt L 0 .w32 < 81
      · simp [hlt] at h0
      · omega
    · cases hge81
  set nmEven : ℤ := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2
  have hNM_ge2 : 2 ≤ (sz₀.NM : ℤ) := by have := F₀.hNM_eq; omega
  have hNM_le : (sz₀.NM : ℤ) ≤ 13108 := by have := F₀.hNM_eq; have := F₀.hseqq_le; omega
  have hnmEven_ge2 : 2 ≤ nmEven := by omega
  have hnmEven_ev : nmEven % 2 = 0 := by omega
  have hnmEven_le : nmEven ≤ (sz₀.NM : ℤ) := by omega
  have lookup3 : ∀ (τ : Ty) (i : Nat) (tInv : SymTerm),
      ([((3, 6854), SymTerm.var (.iter 1)), ((3, 6855), tTwo), ((3, 6856), tRem)] : List (RegKey × SymTerm)).lookup (tyCode τ, i) = some tInv →
      (τ = .bits .w32 ∧ i = 6854 ∧ tInv = .var (.iter 1)) ∨
      (τ = .bits .w32 ∧ i = 6855 ∧ tInv = tTwo) ∨
      (τ = .bits .w32 ∧ i = 6856 ∧ tInv = tRem) := by
    intro τ i tInv hlu
    have hτ3 : tyCode τ = 3 → τ = .bits .w32 := by
      cases τ with
      | pred => simp [tyCode]
      | bits w => cases w <;> simp [tyCode]
    dsimp only [List.lookup] at hlu
    by_cases h1 : ((tyCode τ, i) == (3, 6854)) = true
    · rw [h1] at hlu
      have h1' : tyCode τ = 3 ∧ i = 6854 := by simpa [BEq.beq] using h1
      exact Or.inl ⟨hτ3 h1'.1, h1'.2, Option.some.inj hlu.symm⟩
    · simp only [Bool.eq_false_iff.mpr h1] at hlu
      by_cases h2 : ((tyCode τ, i) == (3, 6855)) = true
      · rw [h2] at hlu
        have h2' : tyCode τ = 3 ∧ i = 6855 := by simpa [BEq.beq] using h2
        exact Or.inr (Or.inl ⟨hτ3 h2'.1, h2'.2, Option.some.inj hlu.symm⟩)
      · simp only [Bool.eq_false_iff.mpr h2] at hlu
        by_cases h3 : ((tyCode τ, i) == (3, 6856)) = true
        · rw [h3] at hlu
          have h3' : tyCode τ = 3 ∧ i = 6856 := by simpa [BEq.beq] using h3
          exact Or.inr (Or.inr ⟨hτ3 h3'.1, h3'.2, Option.some.inj hlu.symm⟩)
        · simp only [Bool.eq_false_iff.mpr h3] at hlu; cases hlu
  refine ⟨fun k => 2 * (k : ℤ) < nmEven, by omega, ?_, ?_⟩
  · -- Entry invariant at `k = 0`
    intro τ i tInv hlu z hz
    rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [SymTerm.eval, updEnv, ↓reduceIte, Option.some.injEq] at hz; subst hz
      split at he6854
      · next hget => rw [hget]; rfl
      · cases he6854
    · unfold isTwoKTerm at htTwo; split at htTwo
      · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
          Option.bind_eq_bind, Option.bind_some, Option.map_some,
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), Option.some.injEq] at hz
        have hz0 : z = 0 := by simp at hz; omega
        subst hz0
        split at he6855
        · next hget => rw [hget]; rfl
        · cases he6855
      · cases htTwo
    · unfold isRemKTerm at htRem; split at htRem
      · next a b =>
        simp only [Bool.and_eq_true] at htRem
        have ha0 := eval_isNmEvenTerm (env := updEnv env (.iter 1) (some 0))
          (by simp [updEnv, hp0]) F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq htRem.1
        have hb0 : b.eval (updEnv env (.iter 1) (some 0)) = some 0 := by
          unfold isTwoKTerm at htRem; split at htRem
          · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
              Option.bind_eq_bind, Option.bind_some, Option.map_some,
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
            norm_num
          · cases htRem.2
        simp only [SymTerm.eval, ha0, hb0, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
          ↓reduceIte, toSigned_w32_eq (x := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2) (by omega) (by omega),
          toSigned_w32_eq (x := 0) (by omega) (by omega), Option.some.injEq] at hz
        have hz_eq : z = nmEven := by
          rw [sub_zero, Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at hz
          exact hz.symm
        subst hz_eq
        exact eval_isNmEvenTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq he6856
      · cases htRem
  · -- Inductive step + ops + exit `postModified` at iteration `k`
    intro k hk_inv
    let envK := updEnv env (.iter 1) (some (k : ℤ))
    have hK_p0 : envK (.param 0 .w32) = some (paramInt L 0 .w32) := by simp [envK, updEnv, hp0]
    have hK_p64 : envK (.param 64 .w64) = some (paramInt L 64 .w64) := by simp [envK, updEnv, hp64]
    have hK_p88 : envK (.param 88 .w64) = some (paramInt L 88 .w64) := by simp [envK, updEnv, hp88]
    have hK_p96 : envK (.param 96 .w64) = some (paramInt L 96 .w64) := by simp [envK, updEnv, hp96]
    have hK_cy : envK (.sreg .ctaidY) = some cy := by simp [envK, updEnv, hcy_env]
    have hK_cz : envK (.sreg .ctaidZ) = some cz := by simp [envK, updEnv, hcz_env]
    have hK_it : envK (.iter 1) = some (k : ℤ) := by simp [envK, updEnv]
    have hk_lt : (k : ℤ) ≤ 6553 := by omega
    have eval_twoK : ∀ t, isTwoKTerm t = true → t.eval envK = some (2 * (k : ℤ)) := by
      intro t ht; unfold isTwoKTerm at ht; split at ht
      · simp only [SymTerm.eval, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
          ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega),
          toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
        congr 1; rw [mul_comm]; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      · cases ht
    have eval_remK : ∀ t, isRemKTerm t = true → t.eval envK = some (nmEven - 2 * (k : ℤ)) := by
      intro t ht; unfold isRemKTerm at ht; split at ht
      · next a b =>
        simp only [Bool.and_eq_true] at ht
        have ha := eval_isNmEvenTerm hK_p0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq ht.1
        have hb := eval_twoK b ht.2
        simp only [SymTerm.eval, ha, hb, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
          ↓reduceIte, toSigned_w32_eq (x := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2) (by omega) (by omega),
          toSigned_w32_eq (x := 2 * (k : ℤ)) (by omega) (by omega)]
        congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      · cases ht
    have hcond_ev : (SymTerm.app2 (.setp .ne { basic := .s, width := .w32 })
        (.app2 (.ibin .add { basic := .s, width := .w32 }) rCond (.const 4294967294))
        (.const 0)).eval envK = some (if nmEven - 2 * (k : ℤ) = 2 then 0 else 1) := by
      have hr := eval_remK rCond hrCond
      simp only [SymTerm.eval, hr, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, Cmp.eval, ITy.read,
        ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nmEven - 2 * (k : ℤ)) (by omega),
        toSigned_w32_neg2]
      have hsub2 : ((nmEven - 2 * (k : ℤ)) + (-2)) % 2 ^ Width.w32.bits = nmEven - 2 * (k : ℤ) - 2 := by
        have : 2 ≤ nmEven - 2 * (k : ℤ) := by omega
        exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
      rw [hsub2, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nmEven - 2 * (k : ℤ) - 2) (by omega),
        toSigned_w32_eq (by omega : (0 : ℤ) ≤ 0) (by omega)]
      by_cases h2 : nmEven - 2 * (k : ℤ) = 2
      · simp [h2]
      · have hne0 : nmEven - 2 * (k : ℤ) - 2 ≠ 0 := by omega
        simp [h2, hne0]
    refine ⟨envK, fun v hv => by simp [envK, updEnv, hv 1 List.mem_cons_self], hK_it,
      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_, ?_⟩
    · -- All 4 loop-body `dQaccum` bulkReduce writes
      intro op hop
      have hop_chk := hops1 op hop
      unfold checkL1178Op at hop_chk; split at hop_chk
      · next s pc addr =>
        intro _
        unfold isLoopDqAddr at hop_chk; split at hop_chk
        · next hb tk =>
          simp only [Bool.and_eq_true] at hop_chk
          have hhb_ev := eval_isHeadBatchSumZY hK_p88 hK_p96 hK_cy hK_cz F₀.hp88_rng F₀.hp96_rng hcy_r hcz_r hop_chk.1
          have htk_ev := eval_twoK tk hop_chk.2
          set baseLin : ℤ := (2 * (k : ℤ)) * 10240
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240 := by omega
          have hbase_lt31 : baseLin < 2 ^ 31 := by omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.var (.param 64 .w64))
                (.app2 (.shl { basic := .b, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    hb (.app1 (.cvt true .w32 true .w64 .w64)
                      (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) tk (.const 10240))))
                  (.const 2))).eval envK =
              some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 +
                cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hm_eq : (2 * (k : ℤ) * 10240) % 2 ^ Width.w32.bits = baseLin :=
              Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            have hw32 : baseLin % 2 ^ Width.w32.bits = baseLin := Int.emod_eq_of_lt hbase_rng.1 (by simp [Width.bits]; omega)
            have hw64 : (2 : ℤ) ^ Width.w64.bits = 2 ^ 64 := rfl
            have hstep := add_shl2_mod64 (paramInt L 64 .w64) (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64)
              baseLin F₀.hp64_rng ⟨hbase_rng.1, hbase_lt31⟩
            simp only [SymTerm.eval, hK_p64, hhb_ev, htk_ev, Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.bind_assoc,
              Fn2.eval, IBin.eval, ITy.read, Fn1.evalIn, Fn1.eval, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2 * (k : ℤ)) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 10240) (by omega),
              hm_eq, hw32, hw64, toSigned_w32_eq hbase_rng.1 hbase_lt31, Int.emod_emod]
            simpa only [Fn2.eval, IBin.eval, ITy.read, Option.bind_eq_bind, Option.bind_some, Option.map_some, ↓reduceIte, hw64] using hstep
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
            hcy_Hk hcz_B hbase_rng rfl⟩
        · next hb c =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hop_chk
          obtain ⟨hhb_chk, hc_cases⟩ := hop_chk
          have hhb_ev := eval_isHeadBatchSumYZ hK_p88 hK_p96 hK_cy hK_cz F₀.hp88_rng F₀.hp96_rng hcy_r hcz_r hhb_chk
          have hc_div : (c = 20480 ∧ c / 4 = 5120) ∨ (c = 40960 ∧ c / 4 = 10240) ∨ (c = 61440 ∧ c / 4 = 15360) := by
            rcases hc_cases with (rfl | rfl) | rfl <;> omega
          set baseLin : ℤ := (2 * (k : ℤ)) * 10240 + c / 4
          have hbase_rng : 0 ≤ baseLin ∧ baseLin + 5120 ≤ (sz₀.NM : ℤ) * 10240 := by
            rcases hc_div with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
          have haddr_ev :
              (SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.app2 (.ibin .add { basic := .s, width := .w64 })
                    (.var (.param 64 .w64))
                    (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                  (.const c))
                (.app2 (.mulWide { basic := .s, width := .w32 })
                  (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
                  (.const 4))).eval envK =
              some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 +
                cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
            have hmw : (SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
                (.const 4)).eval envK = some (((k : ℤ) * 20480 * 4) % 2 ^ 64) := by
              simp only [SymTerm.eval, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
                ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 20480) (by omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 4) (by omega)]
              have hk20 : ((k : ℤ) * 20480) % 2 ^ Width.w32.bits = (k : ℤ) * 20480 :=
                Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
              rw [hk20, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ) * 20480) (by omega)]
              rfl
            have hstep := add_shl2_c_mw_mod64 (paramInt L 64 .w64)
              (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) c (k : ℤ)
              F₀.hp64_rng (by rcases hc_div with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega) ⟨Int.natCast_nonneg _, by omega⟩
            have hstep' : ((((Fn2.eval (.shl { basic := .b, width := .w64 }) ((cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) % 2 ^ 64) 2).bind fun vs =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (paramInt L 64 .w64) vs).bind fun va =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb (((k : ℤ) * 20480 * 4) % 2 ^ 64)) =
                some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) * 4 + c + (k : ℤ) * 20480 * 4) % 2 ^ 64) := by
              simpa only [Option.bind_assoc] using hstep
            have hrew : ((((Fn2.eval (.shl { basic := .b, width := .w64 }) ((cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64) % 2 ^ 64) 2).bind fun vs =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) (paramInt L 64 .w64) vs).bind fun va =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) va c).bind fun vb =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb (((k : ℤ) * 20480 * 4) % 2 ^ 64)) =
                some ((paramInt L 64 .w64 + (cz * paramInt L 96 .w64 + cy * paramInt L 88 .w64 + baseLin) * 4) % 2 ^ 64) := by
              rw [hstep']; congr 1; congr 1
              have hc4 : c / 4 * 4 = c := by rcases hc_div with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
              dsimp only [baseLin]; linarith
            change ((SymTerm.app2 (.ibin .add { basic := .s, width := .w64 })
                (.app2 (.ibin .add { basic := .s, width := .w64 })
                  (.var (.param 64 .w64))
                  (.app2 (.shl { basic := .b, width := .w64 }) hb (.const 2)))
                (.const c)).eval envK).bind (fun vb =>
              ((SymTerm.app2 (.mulWide { basic := .s, width := .w32 })
                (.app2 (.ibin .mulLo { basic := .s, width := .w32 }) (.var (.iter 1)) (.const 20480))
                (.const 4)).eval envK).bind fun vmw =>
                Fn2.eval (.ibin .add { basic := .s, width := .w64 }) vb vmw) = _
            rw [hmw]
            simp only [SymTerm.eval, hK_p64, hhb_ev, Option.bind_eq_bind, Option.bind_some]
            exact hrew
          refine ⟨by decide, _, haddr_ev, dq_bulk_store_valid hC hT hdescs hpre_all hpre₀ F₀
            hcy_Hk hcz_B hbase_rng rfl⟩
        · cases hop_chk
      · cases hop_chk
    · -- Back-edge
      intro _ hne0
      rw [hcond_ev] at hne0
      have hne2 : nmEven - 2 * (k : ℤ) ≠ 2 := by intro heq; simp [heq] at hne0
      have hk1_inv : 2 * ((k + 1 : Nat) : ℤ) < nmEven := by push_cast; omega
      refine ⟨hk1_inv, fun τ i tInv hlu z hz => ?_⟩
      rcases lookup3 τ i tInv hlu with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp only [SymTerm.eval, updEnv, ↓reduceIte, Option.some.injEq] at hz; subst hz
        split at hb6854
        · next hget =>
          rw [hget]
          simp only [SymTerm.eval, hK_it, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
            ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ (k : ℤ)) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 1) (by omega)]
          congr 1; push_cast; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · cases hb6854
      · unfold isTwoKTerm at htTwo; split at htTwo
        · simp only [SymTerm.eval, updEnv, ↓reduceIte, Fn2.eval, IBin.eval, ITy.read,
            Option.bind_eq_bind, Option.bind_some, Option.map_some,
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((k + 1 : Nat) : ℤ)) (by push_cast; omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega), Option.some.injEq] at hz
          have hz_eq : z = 2 * (k : ℤ) + 2 := by
            rw [Int.emod_eq_of_lt (by push_cast; omega) (by simp [Width.bits]; omega)] at hz
            push_cast at hz; omega
          subst hz_eq
          split at hb6855
          · next t hget =>
            rw [hget]
            have ht := eval_twoK t hb6855
            simp only [SymTerm.eval, ht, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
              ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2 * (k : ℤ)) (by omega),
              toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
            congr 1; exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
          · cases hb6855
        · cases htTwo
      · unfold isRemKTerm at htRem; split at htRem
        · next a b =>
          simp only [Bool.and_eq_true] at htRem
          have ha1 := eval_isNmEvenTerm (env := updEnv env (.iter 1) (some ((k + 1 : Nat) : ℤ)))
            (by simp [updEnv, hp0]) F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq htRem.1
          have hb1 : b.eval (updEnv env (.iter 1) (some ((k + 1 : Nat) : ℤ))) = some (2 * (k : ℤ) + 2) := by
            unfold isTwoKTerm at htRem; split at htRem
            · simp only [SymTerm.eval, updEnv, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                Fn2.eval, IBin.eval, ITy.read,
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ ((k + 1 : Nat) : ℤ)) (by push_cast; omega),
                toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2) (by omega)]
              congr 1; push_cast
              rw [show ((k : ℤ) + 1) * 2 = 2 * (k : ℤ) + 2 by ring]
              exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
            · cases htRem.2
          simp only [SymTerm.eval, ha1, hb1, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
            ↓reduceIte, toSigned_w32_eq (x := (sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2) (by omega) (by omega),
            toSigned_w32_eq (x := 2 * (k : ℤ) + 2) (by omega) (by omega), Option.some.injEq] at hz
          have hz_eq : z = nmEven - 2 * (k : ℤ) - 2 := by
            rw [Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)] at hz; omega
          subst hz_eq
          split at hb6856
          · next r hget =>
            rw [hget]
            have hr := eval_remK r hb6856
            simp only [SymTerm.eval, hr, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
              ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ nmEven - 2 * (k : ℤ)) (by omega),
              toSigned_w32_neg2]
            congr 1; rw [show nmEven - 2 * (k : ℤ) + -2 = nmEven - 2 * (k : ℤ) - 2 by ring]
            exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
          · cases hb6856
        · cases htRem
    · -- Exit (`cond ≠ 1`): `nmEven - 2*k = 2` ⇒ `bodyRegs (3, 5617) = r38Post`
      intro _ hne1 τ i tP hlu z hz
      rw [hcond_ev] at hne1
      have heq2 : nmEven - 2 * (k : ℤ) = 2 := by
        by_contra hne; simp [hne] at hne1
      dsimp only [List.lookup] at hlu
      by_cases h1 : ((tyCode τ, i) == (3, 5617)) = true
      · rw [h1] at hlu
        have h1' : tyCode τ = 3 ∧ i = 5617 := by simpa [BEq.beq] using h1
        obtain ⟨hc, rfl⟩ := h1'
        obtain rfl : tP = tPost := Option.some.inj hlu.symm
        have hτ3 : τ = .bits .w32 := by
          cases τ with
          | pred => simp [tyCode] at hc
          | bits w => cases w <;> simp [tyCode] at hc ⊢
        subst hτ3
        have hrp := eval_isR38PostTerm hp0 F₀.hseqq_pos F₀.hseqq_le F₀.hNM_eq hNM_ge2 htPost
        rw [hrp, Option.some.injEq] at hz; subst hz
        split at hb5617
        · next t hget =>
          rw [hget]
          have ht := eval_twoK t hb5617
          simp only [SymTerm.eval, ht, Option.bind_eq_bind, Option.bind_some, Option.map_some, Fn2.eval, IBin.eval, ITy.read,
            ↓reduceIte, toSigned_w32_eq (by omega : (0 : ℤ) ≤ 2 * (k : ℤ)) (by omega),
            toSigned_w32_eq (by omega : (0 : ℤ) ≤ 10240) (by omega)]
          congr 1
          rw [show 2 * (k : ℤ) * 10240 = ((sz₀.NM : ℤ) - (sz₀.NM : ℤ) % 2 - 2) * 10240 by omega]
          exact Int.emod_eq_of_lt (by omega) (by simp [Width.bits]; omega)
        · cases hb5617
      · simp only [Bool.eq_false_iff.mpr h1] at hlu; cases hlu

/-! ## 5. Main Multi-CTA `SGridStep*` Frame & Footprint Theorem -/

set_option maxHeartbeats 1600000 in
/-- **Main Concrete Theorem** for FA-3 `FlashAttnBwdSm90` (`54aefe98c6`):
For ANY launch `L` satisfying `CudaLaunchFits memSpec L`, `TmaMapsFit L`,
`∀ a m, L.tmaps a = some m → m.base % 16 = 0`, `DescsLaid params binding tensorDescs L`,
`L.cluster = ⟨1, 1, 1⟩`, any initial global memory `M₀` with `M₀.CellsLe8` and no `.pair` cell
strictly straddling a non-output address, EVERY multi-CTA `SGridStep*` reachable state `g` from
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
      OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀)
    {g : SGridConfig 𝕜 m n}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    (∀ c : Fin m, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (AllowedWrite L M₀) (fun _ _ => True) (stmtAsyncDsts body) op) := by
  have hchk := checkOut_eq
  unfold checkOut at hchk
  cases hfp : fpExecStmtExt adList loopHints [] [] [] FpTree.empty [] 0 body with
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
                obtain ⟨hcx_lt, hcy_lt, hcz_lt⟩ := hcta_bounds c
                change cid.x < L.nctaid.x at hcx_lt
                change cid.y < L.nctaid.y at hcy_lt
                change cid.z < L.nctaid.z at hcz_lt
                have hcta_param : (L.cta c.val).param = L.param := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by unfold Launch.cta; simp [hcluster, Dim3.size]
                have hcy_lt16 : cid.y < 2 ^ 16 := by have := hC.2.2.1; omega
                have hcz_lt16 : cid.z < 2 ^ 16 := by have := hC.2.2.2.1; omega
                have hcy_Hk : (cid.y : ℤ) < (sz₀.Hk : ℤ) := by rw [F₀.hgy] at hcy_lt; exact_mod_cast hcy_lt
                have hcz_B : (cid.z : ℤ) < (sz₀.B : ℤ) := by rw [F₀.hgz] at hcz_lt; exact_mod_cast hcz_lt
                let env : Var → Option ℤ := fun v =>
                  match v with
                  | .sreg .ctaidY => some (cid.y : ℤ)
                  | .sreg .ctaidZ => some (cid.z : ℤ)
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
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; exact ⟨rfl, by dsimp only [cid] at hcy_lt16; omega⟩
                    · subst hz
                      simp [Launch.sreg, hcta_cluster, Launch.rankOf, Launch.clustered, Dim3.size,
                        show ({ x := 1, y := 1, z := 1 } : Dim3).pos 0 = ⟨0, 0, 0⟩ from rfl] at hv
                      subst hv; exact ⟨rfl, by dsimp only [cid] at hcz_lt16; omega⟩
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
                have hp0 : env (.param 0 .w32) = some (paramInt L 0 .w32) :=
                  hparam_env F₀.hload_0 (by have := F₀.hseqq_pos; omega) (by have := F₀.hseqq_le; simp [Width.bits]; omega)
                have hp64 : env (.param 64 .w64) = some (paramInt L 64 .w64) :=
                  hparam_env F₀.hload_64 F₀.hp64_rng.1 F₀.hp64_rng.2
                have hp88 : env (.param 88 .w64) = some (paramInt L 88 .w64) :=
                  hparam_env F₀.hload_88 F₀.hp88_rng.1 F₀.hp88_rng.2
                have hp96 : env (.param 96 .w64) = some (paramInt L 96 .w64) :=
                  hparam_env F₀.hload_96 F₀.hp96_rng.1 F₀.hp96_rng.2
                have hcy_env : env (.sreg .ctaidY) = some (cid.y : ℤ) := rfl
                have hcz_env : env (.sreg .ctaidZ) = some (cid.z : ℤ) := rfl
                have hp64_r : 0 ≤ paramInt L 64 .w64 ∧ paramInt L 64 .w64 < 2 ^ 64 := F₀.hp64_rng
                have hp88_r : 0 ≤ paramInt L 88 .w64 ∧ paramInt L 88 .w64 < 2 ^ 64 := F₀.hp88_rng
                have hp96_r : 0 ≤ paramInt L 96 .w64 ∧ paramInt L 96 .w64 < 2 ^ 64 := F₀.hp96_rng
                have hcy_r : 0 ≤ (cid.y : ℤ) ∧ (cid.y : ℤ) < 2 ^ 16 := ⟨Int.natCast_nonneg _, by exact_mod_cast hcy_lt16⟩
                have hcz_r : 0 ≤ (cid.z : ℤ) ∧ (cid.z : ℤ) < 2 ^ 16 := ⟨Int.natCast_nonneg _, by exact_mod_cast hcz_lt16⟩
                refine ⟨env, hok, (fun _ h => nomatch h), ?_,
                  (by rw [hroNil]; intro _ h; cases h),
                  (by rw [hshNil]; intro _ h; cases h), ?_⟩
                · exact fun op hop => valid_top_op hC hT hBase16 hdescs hpre_all hpre₀ F₀ hcta_tmaps
                    hp0 hp64 hp88 hp96 hcy_env hcz_env hcy_r hcz_r
                    ⟨Int.natCast_nonneg _, hcy_Hk⟩ ⟨Int.natCast_nonneg _, hcz_B⟩ (hops_chk op hop)
                · rw [hl]
                  intro vc' hvc_mem
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc_mem
                  rcases hvc_mem with rfl | rfl
                  · obtain ⟨epc, er, br, cnd, ops0, rfl, hops0⟩ := checkL1752_elim hvc0_chk
                    unfold SymLoopVCExt.Valid; intro _
                    refine ⟨fun _ => True, trivial, (fun _ _ _ h => nomatch h), fun k _ => ?_⟩
                    refine ⟨updEnv env (.iter 0) (some (k : ℤ)),
                      fun v hv => by simp [updEnv, hv 0 List.mem_cons_self], by simp [updEnv],
                      ?_, (fun _ h => nomatch h), (fun _ h => nomatch h),
                      fun _ _ => ⟨trivial, fun _ _ _ h => nomatch h⟩⟩
                    intro op hop
                    have hld := hops0 op hop
                    unfold checkLoadOnly at hld; split at hld
                    · intro _; refine ⟨_, rfl, fun _ _ _ _ _ _ => ?_⟩
                      split_ifs <;> intro _ _ _ _ <;> trivial
                    · cases hld
                  · exact valid_l1178 hC hT hdescs hpre_all hpre₀ F₀
                      hp0 hp64 hp88 hp96 hcy_env hcz_env hcy_r hcz_r
                      ⟨Int.natCast_nonneg _, hcy_Hk⟩ ⟨Int.natCast_nonneg _, hcz_B⟩ hvc1_chk)
              hm8
              hsteps
          refine ⟨?_, hmain.2.2⟩
          intro a ha
          have hfar : ∀ b w, AllowedWrite L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w haw
            rcases haw with ⟨rfl, h16⟩ | ⟨rfl, h32⟩
            · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w16 (Or.inl (h16 sz₀ s₀ i₀ hpre₀))
              have hw : Width.w16.bytes = 2 := rfl; rw [hw] at hdisj ⊢
              rcases hdisj with h1 | h2
              · right; exact_mod_cast h1
              · left; exact_mod_cast h2
            · have hdisj := ha sz₀ s₀ i₀ hpre₀ (b : ℤ) .w32 (Or.inr (h32 sz₀ s₀ i₀ hpre₀))
              have hw : Width.w32.bytes = 4 := rfl; rw [hw] at hdisj ⊢
              rcases hdisj with h1 | h2
              · right; exact_mod_cast h1
              · left; exact_mod_cast h2
          exact hmain.2.1 a hfar (hnp a)

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_3.FlashAttnBwdSm90.«54aefe98c6».Concrete
