import Lowered.CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90.FlashAttentionBackwardSm90.sm90.FlashAttentionBackwardSm90
import Reconstruct.StmtElab
import Reconstruct.FootprintCert
import Reconstruct.SummaryTactic

/-! Concrete multi-CTA `SGridStep*` global frame & footprint soundness proof for FlashAttention-4
`FlashAttentionBackwardSm90` (`sm90`, `c5dd280e2d`), connecting the compiled PTX directly
(`stmt_of% ptx` → `fpExecPrefix` + `fpExecStmt` → `sgrid_footprint_of_fpExec_shfl_noPairStraddle`)
to `(memSpec).frame L M₀ (CellFnMem.of g.global)` and `AsyncOpAllowed`.

Covers:
- 3 warp-uniform prefix `shfl.sync.idx` terms (`[.unknown, tidX >> 5, tidX >> 5]`);
- 2 4D TMA stores to `mdV` (sites 1250, 1252, tensor map offset 768);
- 2 4D TMA stores to `mdK` (sites 1277, 1279, tensor map offset 640);
- 8 top-level TMA loads + 4 TMA loads inside loop 210 (`invModified = []`);
- Loop 316 (`invModified = [r588 = k * 10240, r589 = k - nb]`): 2 `cp.reduce.async.bulk`
  atomic reductions (`site 326`, `site 333`, `w32 × 5120` each) covering `mdQaccum`'s
  `OutputBufferCell`s across all `k < (seqlen_q + 79) / 80`.

100% release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT/cvc5,
zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 400000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.GridBridge
open PtxSem.Symbolic.Reconstruct.PureCert
open PtxSem.Symbolic.Reconstruct.FootprintCert
open kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0
open CuTe.flash_attention_4.src.flash_attn.cute.flash_bwd_sm90
  (FlashAttentionBackwardSm90_spec)

namespace FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.Concrete

def ptx : String :=
  include_str "../../kernel.ptx"

/-- Concrete compiled PTX `Stmt` of `FlashAttentionBackwardSm90` (`sm90`, `c5dd280e2d`). -/
def body : Stmt :=
  stmt_of% ptx "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0"

/-! ## 1. Single-`rfl` Concrete PTX Prefix & Footprint Certificate -/

private def shflT1 : SymTerm :=
  SymTerm.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .tidX)) (.const 5)

private def t0 : SymTerm :=
  SymTerm.app2 (.ibin .mulHi ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 1717986919)

private def t1 : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shr ⟨.s, .w32⟩) t0 (.const 5))
    (.app2 (.shr ⟨.u, .w32⟩) t0 (.const 31))

private def t2 : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) t1
    (.app3 .selp
      (.app2 (.pbin .and)
        (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295))
        (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32))
          (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80))))
      (.const 1) (.const 0))

private def r588Inv : SymTerm :=
  SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 10240)

private def r589Inv : SymTerm :=
  SymTerm.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.iter 1)) t2

private def r589Entry : SymTerm :=
  SymTerm.app1 (.iun .neg ⟨.s, .w32⟩) t2

private def r588Body : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) r588Inv (.const 10240)

private def r589Body : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w32⟩) r589Inv (.const 1)

private def cond316 : SymTerm :=
  SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) r589Body (.const 0)

private def dqaBase : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 976 .w64))
    (.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 1000 .w64))
        (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 1008 .w64))
          (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ)))))
      (.const 2))

private def dqaAddr0 : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) dqaBase
    (.app2 (.mulWide ⟨.u, .w32⟩) r588Inv (.const 4))

private def dqaAddr1 : SymTerm :=
  SymTerm.app2 (.ibin .add ⟨.s, .w64⟩) dqaAddr0 (.const 20480)

private def invMods316 : FpRegs :=
  [((tyCode B32, 588), r588Inv), ((tyCode B32, 589), r589Inv)]

private def hints : List FpLoopHint :=
  [ { site := 210, iterVar := 0, invModified := [] },
    { site := 316, iterVar := 1, invModified := invMods316 } ]

private def checkShfl : List SymTerm → Bool
  | [.unknown, a, b] => symTermEq a shflT1 && symTermEq b shflT1
  | _ => false

private def matchStore768 : SymTmaOp → Bool
  | .store _ _ (.const 768) _ _ => true
  | _ => false

private def matchStore640 : SymTmaOp → Bool
  | .store _ _ (.const 640) _ _ => true
  | _ => false

private def matchLoad : SymTmaOp → Bool
  | .load _ _ (.const _) _ _ => true
  | _ => false

private def matchDqa0 : SymTmaOp → Bool
  | .memStore _ _ addr .w32 5120 => symTermEq addr dqaAddr0
  | _ => false

private def matchDqa1 : SymTmaOp → Bool
  | .memStore _ _ addr .w32 5120 => symTermEq addr dqaAddr1
  | _ => false

private def checkOps : List SymTmaOp → Bool
  | [s0, s1, s2, s3, l0, l1, l2, l3, l4, l5, l6, l7] =>
    matchStore768 s0 && matchStore768 s1 && matchStore640 s2 && matchStore640 s3 &&
    matchLoad l0 && matchLoad l1 && matchLoad l2 && matchLoad l3 &&
    matchLoad l4 && matchLoad l5 && matchLoad l6 && matchLoad l7
  | _ => false

private def checkLoop210 : SymLoopVC → Bool
  | .mk _ _ _ _ [] _ _ _ bodyOps [] => bodyOps.all matchLoad
  | _ => false

private def checkLoop316 : SymLoopVC → Bool
  | .mk _ 1 _ entryRegs [(k0, v0), (k1, v1)] bodyRegs condTerm _ [op0, op1] [] =>
    decide (k0 = (tyCode B32, 588)) && decide (k1 = (tyCode B32, 589)) &&
    symTermEq v0 r588Inv && symTermEq v1 r589Inv &&
    symTermEq (entryRegs.get B32 588) (.const 0) &&
    symTermEq (entryRegs.get B32 589) r589Entry &&
    symTermEq (bodyRegs.get B32 588) r588Body &&
    symTermEq (bodyRegs.get B32 589) r589Body &&
    symTermEq condTerm cond316 &&
    matchDqa0 op0 && matchDqa1 op1
  | _ => false

private def checkLoops : List SymLoopVC → Bool
  | [lp0, lp1] => checkLoop210 lp0 && checkLoop316 lp1
  | _ => false

private def checkFp : List SymTerm × Bool × Option FpExecOut → Bool
  | (ts, true, some out) => checkShfl ts && checkOps out.ops && checkLoops out.loops
  | _ => false

private def fpRes : List SymTerm × Bool × Option FpExecOut :=
  let ad := stmtAsyncDsts body
  let (rPre, ts, stop, rest) := fpExecPrefix ad [] [] body
  (ts, stop, fpExecStmt ad hints rPre [] rest)

set_option maxHeartbeats 16000000 in
/-- Kernel-verified single-`rfl` prefix + footprint extraction over `body` (`stmt_of% ptx`). -/
private theorem checkFp_eq : checkFp fpRes = true := by
  rfl

private theorem eq_of_checkShfl {ts : List SymTerm} (h : checkShfl ts = true) :
    ts = [.unknown, shflT1, shflT1] := by
  match ts with
  | [.unknown, a, b] =>
    simp only [checkShfl, Bool.and_eq_true] at h
    rw [(symTermEq_iff a shflT1).mp h.1, (symTermEq_iff b shflT1).mp h.2]
  | [] | [_] | [_, _] | [.const _, _, _] | [.var _, _, _] | [.app1 _ _, _, _]
  | [.app2 _ _ _, _, _] | [.app3 _ _ _ _, _, _] | _ :: _ :: _ :: _ :: _ =>
    simp [checkShfl] at h

private theorem eq_of_matchStore768 {op : SymTmaOp} (h : matchStore768 op = true) :
    ∃ site pc cs add, op = .store site pc (.const 768) cs add := by
  cases op with
  | load _ _ _ _ _ | memStore _ _ _ _ _ => simp [matchStore768] at h
  | store site pc tm cs add =>
    cases tm with
    | const c =>
      by_cases hc : c = 768
      · subst hc; exact ⟨site, pc, cs, add, rfl⟩
      · exfalso; unfold matchStore768 at h; split at h <;> simp_all
    | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ | unknown => simp [matchStore768] at h

private theorem eq_of_matchStore640 {op : SymTmaOp} (h : matchStore640 op = true) :
    ∃ site pc cs add, op = .store site pc (.const 640) cs add := by
  cases op with
  | load _ _ _ _ _ | memStore _ _ _ _ _ => simp [matchStore640] at h
  | store site pc tm cs add =>
    cases tm with
    | const c =>
      by_cases hc : c = 640
      · subst hc; exact ⟨site, pc, cs, add, rfl⟩
      · exfalso; unfold matchStore640 at h; split at h <;> simp_all
    | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ | unknown => simp [matchStore640] at h

private theorem eq_of_matchLoad {op : SymTmaOp} (h : matchLoad op = true) :
    ∃ site pc c cs g4, op = .load site pc (.const c) cs g4 := by
  cases op with
  | store _ _ _ _ _ | memStore _ _ _ _ _ => simp [matchLoad] at h
  | load site pc tm cs g4 =>
    cases tm with
    | const c => exact ⟨site, pc, c, cs, g4, rfl⟩
    | var _ | app1 _ _ | app2 _ _ _ | app3 _ _ _ _ | unknown => simp [matchLoad] at h

private theorem eq_of_matchDqa0 {op : SymTmaOp} (h : matchDqa0 op = true) :
    ∃ site pc, op = .memStore site pc dqaAddr0 .w32 5120 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ _ => simp [matchDqa0] at h
  | memStore site pc addr w cnt =>
    cases w <;> try simp [matchDqa0] at h
    by_cases hc : cnt = 5120
    · subst hc
      simp only [matchDqa0] at h
      rw [(symTermEq_iff addr dqaAddr0).mp h]
      exact ⟨site, pc, rfl⟩
    · exfalso; split at h <;> simp_all

private theorem eq_of_matchDqa1 {op : SymTmaOp} (h : matchDqa1 op = true) :
    ∃ site pc, op = .memStore site pc dqaAddr1 .w32 5120 := by
  cases op with
  | store _ _ _ _ _ | load _ _ _ _ _ => simp [matchDqa1] at h
  | memStore site pc addr w cnt =>
    cases w <;> try simp [matchDqa1] at h
    by_cases hc : cnt = 5120
    · subst hc
      simp only [matchDqa1] at h
      rw [(symTermEq_iff addr dqaAddr1).mp h]
      exact ⟨site, pc, rfl⟩
    · exfalso; split at h <;> simp_all

private theorem mem_of_checkOps {ops : List SymTmaOp} (h : checkOps ops = true) :
    ∀ op ∈ ops,
      (∃ site pc cs add, op = .store site pc (.const 768) cs add) ∨
      (∃ site pc cs add, op = .store site pc (.const 640) cs add) ∨
      (∃ site pc c cs g4, op = .load site pc (.const c) cs g4) := by
  match ops with
  | [s0, s1, s2, s3, l0, l1, l2, l3, l4, l5, l6, l7] =>
    simp only [checkOps, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    intro op hop
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (eq_of_matchStore768 h0)
    · exact Or.inl (eq_of_matchStore768 h1)
    · exact Or.inr (Or.inl (eq_of_matchStore640 h2))
    · exact Or.inr (Or.inl (eq_of_matchStore640 h3))
    · exact Or.inr (Or.inr (eq_of_matchLoad h4))
    · exact Or.inr (Or.inr (eq_of_matchLoad h5))
    · exact Or.inr (Or.inr (eq_of_matchLoad h6))
    · exact Or.inr (Or.inr (eq_of_matchLoad h7))
    · exact Or.inr (Or.inr (eq_of_matchLoad h8))
    · exact Or.inr (Or.inr (eq_of_matchLoad h9))
    · exact Or.inr (Or.inr (eq_of_matchLoad h10))
    · exact Or.inr (Or.inr (eq_of_matchLoad h11))
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [checkOps] at h

/-! ## 2. Binding Constants & Pure-Integer Helpers -/

private abbrev p0Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_0"
private abbrev p1Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_1"
private abbrev p2Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_2"
private abbrev p3Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_3"
private abbrev p4Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_4"
private abbrev p5Name  : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_5"
private abbrev p10Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_10"
private abbrev p11Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_11"
private abbrev p12Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_12"
private abbrev p13Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_13"
private abbrev p14Name : String := "kernel_cutlass_kernel_flash_attncuteflash_bwd_sm90FlashAttentionBackwardSm90_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_tensor0000o11101213_0_param_14"

private theorem h_mQ_sh0_str : ((Layout.Expr.var "mQ.shape").get (.lit 0)).toString = "mQ.shape[0]" := rfl
private theorem h_mQ_sh1_str : ((Layout.Expr.var "mQ.shape").get (.lit 1)).toString = "mQ.shape[1]" := rfl
private theorem h_mQ_sh2_str : ((Layout.Expr.var "mQ.shape").get (.lit 2)).toString = "mQ.shape[2]" := rfl
private theorem h_mQ_sh3_str : ((Layout.Expr.var "mQ.shape").get (.lit 3)).toString = "mQ.shape[3]" := rfl
private theorem h_mK_sh0_str : ((Layout.Expr.var "mK.shape").get (.lit 0)).toString = "mK.shape[0]" := rfl
private theorem h_mK_sh1_str : ((Layout.Expr.var "mK.shape").get (.lit 1)).toString = "mK.shape[1]" := rfl
private theorem h_mK_sh2_str : ((Layout.Expr.var "mK.shape").get (.lit 2)).toString = "mK.shape[2]" := rfl
private theorem h_mK_sh3_str : ((Layout.Expr.var "mK.shape").get (.lit 3)).toString = "mK.shape[3]" := rfl
private theorem h_mV_sh0_str : ((Layout.Expr.var "mV.shape").get (.lit 0)).toString = "mV.shape[0]" := rfl
private theorem h_mV_sh1_str : ((Layout.Expr.var "mV.shape").get (.lit 1)).toString = "mV.shape[1]" := rfl
private theorem h_mV_sh2_str : ((Layout.Expr.var "mV.shape").get (.lit 2)).toString = "mV.shape[2]" := rfl
private theorem h_mV_sh3_str : ((Layout.Expr.var "mV.shape").get (.lit 3)).toString = "mV.shape[3]" := rfl
private theorem h_mdO_sh0_str : ((Layout.Expr.var "mdO.shape").get (.lit 0)).toString = "mdO.shape[0]" := rfl
private theorem h_mdO_sh1_str : ((Layout.Expr.var "mdO.shape").get (.lit 1)).toString = "mdO.shape[1]" := rfl
private theorem h_mdO_sh2_str : ((Layout.Expr.var "mdO.shape").get (.lit 2)).toString = "mdO.shape[2]" := rfl
private theorem h_mdO_sh3_str : ((Layout.Expr.var "mdO.shape").get (.lit 3)).toString = "mdO.shape[3]" := rfl
private theorem h_mdK_sh0_str : ((Layout.Expr.var "mdK.shape").get (.lit 0)).toString = "mdK.shape[0]" := rfl
private theorem h_mdK_sh1_str : ((Layout.Expr.var "mdK.shape").get (.lit 1)).toString = "mdK.shape[1]" := rfl
private theorem h_mdK_sh2_str : ((Layout.Expr.var "mdK.shape").get (.lit 2)).toString = "mdK.shape[2]" := rfl
private theorem h_mdK_sh3_str : ((Layout.Expr.var "mdK.shape").get (.lit 3)).toString = "mdK.shape[3]" := rfl
private theorem h_mdK_st0_str : ((Layout.Expr.var "mdK.stride").get (.lit 0)).toString = "mdK.stride[0]" := rfl
private theorem h_mdK_st1_str : ((Layout.Expr.var "mdK.stride").get (.lit 1)).toString = "mdK.stride[1]" := rfl
private theorem h_mdK_st2_str : ((Layout.Expr.var "mdK.stride").get (.lit 2)).toString = "mdK.stride[2]" := rfl
private theorem h_mdK_st3_str : ((Layout.Expr.var "mdK.stride").get (.lit 3)).toString = "mdK.stride[3]" := rfl
private theorem h_mdK_ex0_str : ((Layout.Expr.var "mdK.extent").get (.lit 0)).toString = "mdK.extent[0]" := rfl
private theorem h_mdK_ex1_str : ((Layout.Expr.var "mdK.extent").get (.lit 1)).toString = "mdK.extent[1]" := rfl
private theorem h_mdK_ex2_str : ((Layout.Expr.var "mdK.extent").get (.lit 2)).toString = "mdK.extent[2]" := rfl
private theorem h_mdK_ex3_str : ((Layout.Expr.var "mdK.extent").get (.lit 3)).toString = "mdK.extent[3]" := rfl
private theorem h_mdV_sh0_str : ((Layout.Expr.var "mdV.shape").get (.lit 0)).toString = "mdV.shape[0]" := rfl
private theorem h_mdV_sh1_str : ((Layout.Expr.var "mdV.shape").get (.lit 1)).toString = "mdV.shape[1]" := rfl
private theorem h_mdV_sh2_str : ((Layout.Expr.var "mdV.shape").get (.lit 2)).toString = "mdV.shape[2]" := rfl
private theorem h_mdV_sh3_str : ((Layout.Expr.var "mdV.shape").get (.lit 3)).toString = "mdV.shape[3]" := rfl
private theorem h_mdV_st0_str : ((Layout.Expr.var "mdV.stride").get (.lit 0)).toString = "mdV.stride[0]" := rfl
private theorem h_mdV_st1_str : ((Layout.Expr.var "mdV.stride").get (.lit 1)).toString = "mdV.stride[1]" := rfl
private theorem h_mdV_st2_str : ((Layout.Expr.var "mdV.stride").get (.lit 2)).toString = "mdV.stride[2]" := rfl
private theorem h_mdV_st3_str : ((Layout.Expr.var "mdV.stride").get (.lit 3)).toString = "mdV.stride[3]" := rfl
private theorem h_mdV_ex0_str : ((Layout.Expr.var "mdV.extent").get (.lit 0)).toString = "mdV.extent[0]" := rfl
private theorem h_mdV_ex1_str : ((Layout.Expr.var "mdV.extent").get (.lit 1)).toString = "mdV.extent[1]" := rfl
private theorem h_mdV_ex2_str : ((Layout.Expr.var "mdV.extent").get (.lit 2)).toString = "mdV.extent[2]" := rfl
private theorem h_mdV_ex3_str : ((Layout.Expr.var "mdV.extent").get (.lit 3)).toString = "mdV.extent[3]" := rfl
private theorem h_mLSE_sh0_str : ((Layout.Expr.var "mLSE.shape").get (.lit 0)).toString = "mLSE.shape[0]" := rfl
private theorem h_mLSE_sh1_str : ((Layout.Expr.var "mLSE.shape").get (.lit 1)).toString = "mLSE.shape[1]" := rfl
private theorem h_mLSE_sh2_str : ((Layout.Expr.var "mLSE.shape").get (.lit 2)).toString = "mLSE.shape[2]" := rfl
private theorem h_mLSE_st1_str : ((Layout.Expr.var "mLSE.stride").get (.lit 1)).toString = "mLSE.stride[1]" := rfl
private theorem h_mLSE_st2_str : ((Layout.Expr.var "mLSE.stride").get (.lit 2)).toString = "mLSE.stride[2]" := rfl
private theorem h_mdP_sh0_str : ((Layout.Expr.var "mdPsum.shape").get (.lit 0)).toString = "mdPsum.shape[0]" := rfl
private theorem h_mdP_sh1_str : ((Layout.Expr.var "mdPsum.shape").get (.lit 1)).toString = "mdPsum.shape[1]" := rfl
private theorem h_mdP_sh2_str : ((Layout.Expr.var "mdPsum.shape").get (.lit 2)).toString = "mdPsum.shape[2]" := rfl
private theorem h_mdP_st1_str : ((Layout.Expr.var "mdPsum.stride").get (.lit 1)).toString = "mdPsum.stride[1]" := rfl
private theorem h_mdP_st2_str : ((Layout.Expr.var "mdPsum.stride").get (.lit 2)).toString = "mdPsum.stride[2]" := rfl
private theorem h_mdQa_sh0_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 0)).toString = "mdQaccum.shape[0]" := rfl
private theorem h_mdQa_sh1_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 1)).toString = "mdQaccum.shape[1]" := rfl
private theorem h_mdQa_sh2_str : ((Layout.Expr.var "mdQaccum.shape").get (.lit 2)).toString = "mdQaccum.shape[2]" := rfl
private theorem h_mdQa_st1_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 1)).toString = "mdQaccum.stride[1]" := rfl
private theorem h_mdQa_st2_str : ((Layout.Expr.var "mdQaccum.stride").get (.lit 2)).toString = "mdQaccum.stride[2]" := rfl

private theorem h_mQ_sh0_val  : binding "mQ.shape[0]"  = some (.param p0Name 0  (.int .w32 true)) := rfl
private theorem h_mQ_sh1_val  : binding "mQ.shape[1]"  = some (.param p0Name 4  (.int .w32 true)) := rfl
private theorem h_mQ_sh2_val  : binding "mQ.shape[2]"  = some (.param p0Name 8  (.int .w32 true)) := rfl
private theorem h_mQ_sh3_val  : binding "mQ.shape[3]"  = some (.param p0Name 12 (.int .w32 true)) := rfl
private theorem h_mK_sh0_val  : binding "mK.shape[0]"  = some (.param p1Name 0  (.int .w32 true)) := rfl
private theorem h_mK_sh1_val  : binding "mK.shape[1]"  = some (.param p1Name 4  (.int .w32 true)) := rfl
private theorem h_mK_sh2_val  : binding "mK.shape[2]"  = some (.param p1Name 8  (.int .w32 true)) := rfl
private theorem h_mK_sh3_val  : binding "mK.shape[3]"  = some (.param p1Name 12 (.int .w32 true)) := rfl
private theorem h_mV_sh0_val  : binding "mV.shape[0]"  = some (.param p2Name 0  (.int .w32 true)) := rfl
private theorem h_mV_sh1_val  : binding "mV.shape[1]"  = some (.param p2Name 4  (.int .w32 true)) := rfl
private theorem h_mV_sh2_val  : binding "mV.shape[2]"  = some (.param p2Name 8  (.int .w32 true)) := rfl
private theorem h_mV_sh3_val  : binding "mV.shape[3]"  = some (.param p2Name 12 (.int .w32 true)) := rfl
private theorem h_mdO_sh0_val : binding "mdO.shape[0]" = some (.param p3Name 0  (.int .w32 true)) := rfl
private theorem h_mdO_sh1_val : binding "mdO.shape[1]" = some (.param p3Name 4  (.int .w32 true)) := rfl
private theorem h_mdO_sh2_val : binding "mdO.shape[2]" = some (.param p3Name 8  (.int .w32 true)) := rfl
private theorem h_mdO_sh3_val : binding "mdO.shape[3]" = some (.param p3Name 12 (.int .w32 true)) := rfl
private theorem h_mdK_sh0_val : binding "mdK.shape[0]" = some (.param p4Name 0  (.int .w32 true)) := rfl
private theorem h_mdK_sh1_val : binding "mdK.shape[1]" = some (.param p4Name 4  (.int .w32 true)) := rfl
private theorem h_mdK_sh2_val : binding "mdK.shape[2]" = some (.param p4Name 8  (.int .w32 true)) := rfl
private theorem h_mdK_sh3_val : binding "mdK.shape[3]" = some (.param p4Name 12 (.int .w32 true)) := rfl
private theorem h_mdK_ex0_val : binding "mdK.extent[0]" = some (.param p4Name 4 (.int .w32 true)) := rfl
private theorem h_mdK_ex1_val : binding "mdK.extent[1]" = some (.param p4Name 0 (.int .w32 true)) := rfl
private theorem h_mdK_ex2_val : binding "mdK.extent[2]" = some (.param p4Name 8 (.int .w32 true)) := rfl
private theorem h_mdK_ex3_val : binding "mdK.extent[3]" = some (.param p4Name 12 (.int .w32 true)) := rfl
private theorem h_mdK_st0_val : binding "mdK.stride[0]" = some (.tensorMap p10Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mdK_st1_val : binding "mdK.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mdK_st2_val : binding "mdK.stride[2]" = some (.tensorMap p10Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mdK_st3_val : binding "mdK.stride[3]" = some (.tensorMap p10Name 0 (.stride 2 2) (.int .w64 true)) := rfl
private theorem h_mdV_sh0_val : binding "mdV.shape[0]" = some (.param p5Name 0  (.int .w32 true)) := rfl
private theorem h_mdV_sh1_val : binding "mdV.shape[1]" = some (.param p5Name 4  (.int .w32 true)) := rfl
private theorem h_mdV_sh2_val : binding "mdV.shape[2]" = some (.param p5Name 8  (.int .w32 true)) := rfl
private theorem h_mdV_sh3_val : binding "mdV.shape[3]" = some (.param p5Name 12 (.int .w32 true)) := rfl
private theorem h_mdV_ex0_val : binding "mdV.extent[0]" = some (.param p5Name 4 (.int .w32 true)) := rfl
private theorem h_mdV_ex1_val : binding "mdV.extent[1]" = some (.param p5Name 0 (.int .w32 true)) := rfl
private theorem h_mdV_ex2_val : binding "mdV.extent[2]" = some (.param p5Name 8 (.int .w32 true)) := rfl
private theorem h_mdV_ex3_val : binding "mdV.extent[3]" = some (.param p5Name 12 (.int .w32 true)) := rfl
private theorem h_mdV_st0_val : binding "mdV.stride[0]" = some (.tensorMap p11Name 0 (.stride 0 2) (.int .w64 true)) := rfl
private theorem h_mdV_st1_val : binding "mdV.stride[1]" = some (.compileTime 1) := rfl
private theorem h_mdV_st2_val : binding "mdV.stride[2]" = some (.tensorMap p11Name 0 (.stride 1 2) (.int .w64 true)) := rfl
private theorem h_mdV_st3_val : binding "mdV.stride[3]" = some (.tensorMap p11Name 0 (.stride 2 2) (.int .w64 true)) := rfl
private theorem h_mLSE_sh0_val : binding "mLSE.shape[0]" = some (.param p12Name 8 (.int .w32 true)) := rfl
private theorem h_mLSE_sh1_val : binding "mLSE.shape[1]" = some (.param p12Name 12 (.int .w32 true)) := rfl
private theorem h_mLSE_sh2_val : binding "mLSE.shape[2]" = some (.param p12Name 16 (.int .w32 true)) := rfl
private theorem h_mLSE_st1_val : binding "mLSE.stride[1]" = some (.param p12Name 24 (.int .w64 true)) := rfl
private theorem h_mLSE_st2_val : binding "mLSE.stride[2]" = some (.param p12Name 32 (.int .w64 true)) := rfl
private theorem h_mdP_sh0_val : binding "mdPsum.shape[0]" = some (.param p13Name 8 (.int .w32 true)) := rfl
private theorem h_mdP_sh1_val : binding "mdPsum.shape[1]" = some (.param p13Name 12 (.int .w32 true)) := rfl
private theorem h_mdP_sh2_val : binding "mdPsum.shape[2]" = some (.param p13Name 16 (.int .w32 true)) := rfl
private theorem h_mdP_st1_val : binding "mdPsum.stride[1]" = some (.param p13Name 24 (.int .w64 true)) := rfl
private theorem h_mdP_st2_val : binding "mdPsum.stride[2]" = some (.param p13Name 32 (.int .w64 true)) := rfl
private theorem h_mdQa_sh0_val : binding "mdQaccum.shape[0]" = some (.param p14Name 8 (.int .w32 true)) := rfl
private theorem h_mdQa_sh1_val : binding "mdQaccum.shape[1]" = some (.param p14Name 12 (.int .w32 true)) := rfl
private theorem h_mdQa_sh2_val : binding "mdQaccum.shape[2]" = some (.param p14Name 16 (.int .w32 true)) := rfl
private theorem h_mdQa_st0_val : binding "mdQaccum.stride[0]" = some (.compileTime 1) := rfl
private theorem h_mdQa_st1_val : binding "mdQaccum.stride[1]" = some (.param p14Name 24 (.int .w64 true)) := rfl
private theorem h_mdQa_st2_val : binding "mdQaccum.stride[2]" = some (.param p14Name 32 (.int .w64 true)) := rfl
private theorem h_mdQa_sh3_none : binding "mdQaccum.shape[3]" = none := rfl

section ConcreteProof
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

/-- Allowed global writes: either an `OutputCell` (`mdK`, `mdV`) or an `OutputBufferCell`
(`mdQaccum` including block-80 padding rows) across all valid spec instances at `(L, M₀)`. -/
def OutputOrBufCellOf (L : Launch 𝕜) (M₀ : Mem 𝕜) (b : Addr) (w : Width) : Prop :=
  ∀ sz s i,
    (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ (b : ℤ) w ∨
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L (b : ℤ) w

private theorem cuda_param_off {L : Launch 𝕜} (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (srcName ptxName : String) (fieldOff off : Nat) (ty : SrcType) (fp : Param) (w : Width)
    (hbind : binding srcName = some (.param ptxName fieldOff ty))
    (hfp : fp ∈ params) (hnm : fp.name = ptxName) (hoff : fp.offset + fieldOff = off)
    (hw : ty.ptxWidth = some w) (hnf : ∀ fmt, ty ≠ .float fmt) :
    MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
  subst hoff
  have h := hC.2.2.2.2 srcName ptxName fieldOff ty hbind fp hfp hnm
  cases ty with
  | float fmt => exact absurd rfl (hnf fmt)
  | int _ _ | bool | pointer _ =>
    obtain ⟨_z, _hc, _h0, _hlt⟩ := h w hw
    have _hload := (fun {a} (hc : MemRead.cellAt? L.param a w = some (.int _z)) => show MemRead.load L.param a w = some (.int _z) from by unfold MemRead.load; rw [hc]; rfl) _hc
    have _hint := (fun {a} (hl : MemRead.load L.param a w = some (.int _z)) => show MemRead.intAt? L.param a w = some _z from by simp [MemRead.intAt?, hl]) _hload
    have _hp := (fun {a} (hi : MemRead.intAt? L.param a w = some _z) => show paramInt L a w = _z from by simp [paramInt, Mem.intAt?, hi]) _hint
    exact ⟨by rw [_hp]; exact _hload, by rw [_hp]; exact _hint, by rw [_hp]; exact _h0, by rw [_hp]; exact _hlt⟩

private theorem of_ite_not_zero {P : Prop} [Decidable P] {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.int 1) ∨
         ∃ x, (if ¬ P then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.real x) ∧ x = c) :
    P ∧ (r = some (.int 1) ∨ ∃ x, r = some (.real x) ∧ x = c) := by
  by_cases hp : P
  · simp only [hp, not_true_eq_false, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, not_false_eq_true, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_one_zero {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if P then 1 else 0)) = some (.real x) ∧ x = c) : P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_bool_zero {P : Prop} [Decidable P] {r : Option (SrcValue 𝕜)} {c : ExtReal 𝕜}
    (h : (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.int 1) ∨
         ∃ x, (if (if P then (1 : ℤ) else 0) = 0 then some (SrcValue.int (𝕜 := 𝕜) 0) else r) = some (.real x) ∧ x = c) :
    P ∧ (r = some (.int 1) ∨ ∃ x, r = some (.real x) ∧ x = c) := by
  by_cases hp : P
  · simp only [hp, ↓reduceIte, one_ne_zero] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem of_ite_not_zero_one {P : Prop} [Decidable P] {c : ExtReal 𝕜}
    (h : some (SrcValue.int (𝕜 := 𝕜) (if ¬(if P then (1 : ℤ) else 0) = 0 then 1 else 0)) = some (.int 1) ∨
         ∃ x, some (SrcValue.int (𝕜 := 𝕜) (if ¬(if P then (1 : ℤ) else 0) = 0 then 1 else 0)) = some (.real x) ∧ x = c) :
    P := by
  by_cases hp : P
  · exact hp
  · simp only [hp, ↓reduceIte, not_true_eq_false] at h
    rcases h with h | ⟨_, h, _⟩ <;> cases h

private theorem signed32_eq_nat {x : ℤ} {n : ℕ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : signedBits .w32 x = (n : ℤ)) : x = (n : ℤ) ∧ n < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem signed32_eq_signed32 {x y : ℤ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (hy0 : 0 ≤ y) (hy32 : y < 2 ^ 32) (h : signedBits .w32 x = signedBits .w32 y) : x = y := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private theorem signed32_pos {x : ℤ} (hx0 : 0 ≤ x) (hx32 : x < 2 ^ 32)
    (h : 0 < signedBits .w32 x) : 0 < x ∧ x < 2 ^ 31 := by
  simp only [signedBits, Width.bits, Nat.reduceSub, Int.reducePow] at h
  split_ifs at h <;> omega

private def Tma4Info (L : Launch 𝕜) (off d0 d1 d2 d3 : ℕ) : Prop :=
  ∃ m : TensorMap, L.tmaps off = some m ∧ m.elem = .w16 ∧ m.dims = [d0, d1, d2, d3] ∧
    m.wellFormed = true ∧ m.base < 2 ^ 64 ∧
    ∃ s0 s1 s2 : ℕ, m.strides = [s0, s1, s2] ∧
      s0 % 16 = 0 ∧ s0 < 2 ^ 40 ∧ s1 % 16 = 0 ∧ s1 < 2 ^ 40 ∧ s2 % 16 = 0 ∧ s2 < 2 ^ 40

private theorem tma4_of_mapLaid {L : Launch 𝕜} {off d0 d1 d2 d3 : ℕ}
    (hT : TmaMapsFit L) {m : TensorMap}
    (hm_eq : L.tmaps off = some m)
    (helem : (SrcType.float .bf16).ptxWidth = some m.elem)
    (hext : [some (d0 : ℤ), some (d1 : ℤ), some (d2 : ℤ), some (d3 : ℤ)] = m.dims.map (fun x => some (x : ℤ))) :
    Tma4Info L off d0 d1 d2 d3 := by
  have helem' : m.elem = .w16 := by
    change some Width.w16 = some m.elem at helem
    exact (Option.some.inj helem).symm
  have hdims : m.dims = [d0, d1, d2, d3] := by
    match hd0 : m.dims with
    | [a0, a1, a2, a3] =>
      rw [hd0] at hext
      injection hext with h0 h1
      injection h1 with h1 h2
      injection h2 with h2 h3
      injection h3 with h3 _
      simp only [Option.some.injEq, Int.ofNat_inj] at h0 h1 h2 h3
      subst h0 h1 h2 h3; rfl
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hd0] at hext
  have hmw := hT off m hm_eq
  obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
  rw [hdims] at hslen
  have hstr : ∃ s0 s1 s2 : ℕ, m.strides = [s0, s1, s2] ∧
      s0 % 16 = 0 ∧ s0 < 2 ^ 40 ∧ s1 % 16 = 0 ∧ s1 < 2 ^ 40 ∧ s2 % 16 = 0 ∧ s2 < 2 ^ 40 := by
    match hs : m.strides with
    | [s0, s1, s2] =>
      have h0 := hsf s0 (by simp [hs])
      have h1 := hsf s1 (by simp [hs])
      have h2 := hsf s2 (by simp [hs])
      exact ⟨s0, s1, s2, rfl, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hs] at hslen
  exact ⟨m, hm_eq, helem', hdims, hmw.1, hmw.2.1, hstr⟩

private def preSq (L : Launch 𝕜) : ℕ := (paramInt L 0 .w32).toNat
private def preSk (L : Launch 𝕜) : ℕ := (paramInt L 16 .w32).toNat

private structure ConcretePreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hsq_pos    : 0 < preSq L
  hsq_lt     : preSq L < 2 ^ 31
  hsk_pos    : 0 < preSk L
  hsk_lt     : preSk L < 2 ^ 31
  hD         : sz.D = 128
  hDv        : sz.Dv = 128
  hHk_pos    : 0 < sz.Hk
  hHk_lt     : sz.Hk < 2 ^ 31
  hG         : sz.G = 1
  hB_lt      : sz.B < 2 ^ 31
  hseq_q     : ∀ b : Fin sz.B, sz.seqlen_q b = preSq L
  hseq_k     : ∀ b : Fin sz.B, sz.seqlen_k b = preSk L
  hnb_bound  : ((preSq L + 79) / 80) * 10240 < 2 ^ 31
  hgx        : L.nctaid.x = (preSk L + 127) / 128
  hgy        : L.nctaid.y = sz.Hk
  hgz        : L.nctaid.z = sz.B
  hload_0    : MemRead.load L.param 0 .w32 = some (.int (preSq L : ℤ))
  hload_976  : MemRead.load L.param 976 .w64 = some (.int (paramInt L 976 .w64))
  hint_976   : MemRead.intAt? L.param 976 .w64 = some (paramInt L 976 .w64)
  h976_0     : 0 ≤ paramInt L 976 .w64
  h976_64    : paramInt L 976 .w64 < 2 ^ 64
  hint_984   : MemRead.intAt? L.param 984 .w32 = some ((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ)
  hint_988   : MemRead.intAt? L.param 988 .w32 = some (sz.Hk : ℤ)
  hint_992   : MemRead.intAt? L.param 992 .w32 = some (sz.B : ℤ)
  hload_1000 : MemRead.load L.param 1000 .w64 = some (.int (paramInt L 1000 .w64))
  hint_1000  : MemRead.intAt? L.param 1000 .w64 = some (paramInt L 1000 .w64)
  h1000_0    : 0 ≤ paramInt L 1000 .w64
  h1000_64   : paramInt L 1000 .w64 < 2 ^ 64
  hload_1008 : MemRead.load L.param 1008 .w64 = some (.int (paramInt L 1008 .w64))
  hint_1008  : MemRead.intAt? L.param 1008 .w64 = some (paramInt L 1008 .w64)
  h1008_0    : 0 ≤ paramInt L 1008 .w64
  h1008_64   : paramInt L 1008 .w64 < 2 ^ 64
  hmdK       : 0 < sz.B → Tma4Info L 640 128 (preSk L) sz.Hk sz.B
  hmdV       : 0 < sz.B → Tma4Info L 768 128 (preSk L) sz.Hk sz.B
  hobuf      : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀

private structure BasicPreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hsq_pos : 0 < preSq L
  hsq_lt  : preSq L < 2 ^ 31
  hsk_pos : 0 < preSk L
  hsk_lt  : preSk L < 2 ^ 31
  hD      : sz.D = 128
  hDv     : sz.Dv = 128
  hHk_pos : 0 < sz.Hk
  hHk_lt  : sz.Hk < 2 ^ 31
  hG      : sz.G = 1
  hB_lt   : sz.B < 2 ^ 31
  hseq_q  : ∀ b : Fin sz.B, sz.seqlen_q b = preSq L
  hseq_k  : ∀ b : Fin sz.B, sz.seqlen_k b = preSk L
  hload_0 : MemRead.load L.param 0 .w32 = some (.int (preSq L : ℤ))
  hint_0  : MemRead.intAt? L.param 0 .w32 = some (preSq L : ℤ)
  hint_4  : MemRead.intAt? L.param 4 .w32 = some 128
  hint_8  : MemRead.intAt? L.param 8 .w32 = some (sz.Hk : ℤ)
  hint_12 : MemRead.intAt? L.param 12 .w32 = some (sz.B : ℤ)
  hint_16 : MemRead.intAt? L.param 16 .w32 = some (preSk L : ℤ)
  hint_24 : MemRead.intAt? L.param 24 .w32 = some (sz.Hk : ℤ)
  hint_36 : MemRead.intAt? L.param 36 .w32 = some 128

private theorem extract_basic_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    BasicPreFacts L sz := by
  have f0  := cuda_param_off hC "mQ.shape[0]" p0Name 0  0  (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f4  := cuda_param_off hC "mQ.shape[1]" p0Name 4  4  (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f8  := cuda_param_off hC "mQ.shape[2]" p0Name 8  8  (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f12 := cuda_param_off hC "mQ.shape[3]" p0Name 12 12 (.int .w32 true) (params[0]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f16 := cuda_param_off hC "mK.shape[0]" p1Name 0  16 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f24 := cuda_param_off hC "mK.shape[2]" p1Name 8  24 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f36 := cuda_param_off hC "mV.shape[1]" p2Name 4  36 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  simp only [Width.bits, Int.reducePow] at f0 f4 f8 f12 f16 f24 f36
  have hExtracted := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, hSeqQ, hSeqK, _, _, _, _, _, _, _, _, _, hQH, hPos, _, hHdim, _,
      _, _, _, _, hB, hHk, hG, hD, hDv, _, _, _⟩
    exact And.intro hSeqQ (And.intro hSeqK (And.intro hQH (And.intro hPos (And.intro hHdim
      (And.intro hB (And.intro hHk (And.intro hG (And.intro hD hDv))))))))
  clear hpre
  rcases hExtracted with ⟨hSeqQ, hSeqK, hQH, hPos, hHdim, hB, hHk, hG, hD, hDv⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p0Name, p1Name, p2Name,
    h_mQ_sh0_str, h_mQ_sh1_str, h_mQ_sh2_str, h_mQ_sh3_str,
    h_mK_sh0_str, h_mK_sh2_str, h_mV_sh1_str,
    h_mQ_sh0_val, h_mQ_sh1_val, h_mQ_sh2_val, h_mQ_sh3_val,
    h_mK_sh0_val, h_mK_sh2_val, h_mV_sh1_val,
    f0.2.1, f4.2.1, f8.2.1, f12.2.1, f16.2.1, f24.2.1, f36.2.1] at hSeqQ hSeqK hQH hPos hHdim hB hHk hG hD hDv
  simp only [Option.isSome_some, Option.bind_some, ↓reduceIte] at hSeqQ hSeqK hQH hPos hHdim hB hHk hG hD hDv
  obtain ⟨hPos0, hPos1⟩ := of_ite_bool_zero hPos
  have hPos1' := of_ite_not_zero_one hPos1
  have hPos_q := signed32_pos f0.2.2.1 f0.2.2.2 hPos0
  have hPos_k := signed32_pos f16.2.2.1 f16.2.2.2 hPos1'
  have hsq_cast : (preSq L : ℤ) = paramInt L 0 .w32 := by
    dsimp [preSq]; exact Int.toNat_of_nonneg (by omega)
  have hsk_cast : (preSk L : ℤ) = paramInt L 16 .w32 := by
    dsimp [preSk]; exact Int.toNat_of_nonneg (by omega)
  have hsq_pos : 0 < preSq L := by omega
  have hsq_lt  : preSq L < 2 ^ 31 := by omega
  have hsk_pos : 0 < preSk L := by omega
  have hsk_lt  : preSk L < 2 ^ 31 := by omega
  have hB_eq  : paramInt L 12 .w32 = (sz.B : ℤ) ∧ sz.B < 2 ^ 31 :=
    signed32_eq_nat f12.2.2.1 f12.2.2.2 hB.2
  have hHk_eq : paramInt L 24 .w32 = (sz.Hk : ℤ) ∧ sz.Hk < 2 ^ 31 :=
    signed32_eq_nat f24.2.2.1 f24.2.2.2 hHk.2
  have hD_eq  : paramInt L 4 .w32 = (sz.D : ℤ) ∧ sz.D < 2 ^ 31 :=
    signed32_eq_nat f4.2.2.1 f4.2.2.2 hD.2
  have hDv_eq : paramInt L 36 .w32 = (sz.Dv : ℤ) ∧ sz.Dv < 2 ^ 31 :=
    signed32_eq_nat f36.2.2.1 f36.2.2.2 hDv.2
  have hQH' := of_ite_one_zero hQH
  have hQ2_eq : paramInt L 8 .w32 = (sz.Hk : ℤ) :=
    (signed32_eq_signed32 f8.2.2.1 f8.2.2.2 f24.2.2.1 f24.2.2.2 hQH').trans hHk_eq.1
  have hHk_pos : 0 < sz.Hk := by
    by_contra h0
    have hHk0 : sz.Hk = 0 := by omega
    rw [hQ2_eq, hHk_eq.1, hHk0] at hG; simp [signedBits] at hG
  have hG_eq : sz.G = 1 := by
    have hHk_lt := hHk_eq.2
    rw [hQ2_eq, hHk_eq.1] at hG
    have hs : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) :=
      signedBits_w32_of_lt (by clear hSeqQ hSeqK hQH hPos hHdim hB hHk hG hD hDv; omega)
    rw [hs] at hG
    have hne : (sz.Hk : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hHk_pos)
    simp only [hne, ↓reduceIte, Int.tdiv_self hne, Option.some.injEq, SrcValue.int.injEq,
      Option.bind_some, SrcValue.toInt] at hG
    rcases hG with ⟨_, hG⟩ | ⟨_, _, hG, _⟩
    · exact (Int.ofNat.inj hG).symm
    · cases hG
  obtain ⟨hD128_raw, hDv128_raw⟩ := of_ite_not_zero hHdim
  have hDv128_eq := of_ite_one_zero hDv128_raw
  have hD_128 : sz.D = 128 := by
    rw [hD_eq.1, signedBits_w32_of_lt (by omega)] at hD128_raw; omega
  have hDv_128 : sz.Dv = 128 := by
    rw [hDv_eq.1, signedBits_w32_of_lt (by omega)] at hDv128_eq; omega
  have hseq_q : ∀ b : Fin sz.B, sz.seqlen_q b = preSq L := fun b => by
    have hb := (hSeqQ b).2
    rw [signedBits_w32_of_lt (by omega), ← hsq_cast] at hb; omega
  have hseq_k : ∀ b : Fin sz.B, sz.seqlen_k b = preSk L := fun b => by
    have hb := (hSeqK b).2
    rw [signedBits_w32_of_lt (by omega), ← hsk_cast] at hb; omega
  have hload_0 := f0.1; rw [← hsq_cast] at hload_0
  have hint_0  := f0.2.1; rw [← hsq_cast] at hint_0
  have hint_4  := f4.2.1; rw [hD_eq.1, hD_128] at hint_4
  have hint_8  := f8.2.1; rw [hQ2_eq] at hint_8
  have hint_12 := f12.2.1; rw [hB_eq.1] at hint_12
  have hint_16 := f16.2.1; rw [← hsk_cast] at hint_16
  have hint_24 := f24.2.1; rw [hHk_eq.1] at hint_24
  have hint_36 := f36.2.1; rw [hDv_eq.1, hDv_128] at hint_36
  exact ⟨hsq_pos, hsq_lt, hsk_pos, hsk_lt, hD_128, hDv_128, hHk_pos, hHk_eq.2, hG_eq, hB_eq.2,
    hseq_q, hseq_k, hload_0, hint_0, hint_4, hint_8, hint_12, hint_16, hint_24, hint_36⟩

private structure ShapePreFacts (L : Launch 𝕜) (sz : Sizes) : Prop where
  hint_64 : MemRead.intAt? L.param 64 .w32 = some (preSk L : ℤ)
  hint_68 : MemRead.intAt? L.param 68 .w32 = some 128
  hint_72 : MemRead.intAt? L.param 72 .w32 = some (sz.Hk : ℤ)
  hint_76 : MemRead.intAt? L.param 76 .w32 = some (sz.B : ℤ)
  hint_80 : MemRead.intAt? L.param 80 .w32 = some (preSk L : ℤ)
  hint_84 : MemRead.intAt? L.param 84 .w32 = some 128
  hint_88 : MemRead.intAt? L.param 88 .w32 = some (sz.Hk : ℤ)
  hint_92 : MemRead.intAt? L.param 92 .w32 = some (sz.B : ℤ)
  hgx     : L.nctaid.x = (preSk L + 127) / 128
  hgy     : L.nctaid.y = sz.Hk
  hgz     : L.nctaid.z = sz.B

private theorem extract_shape_facts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (B : BasicPreFacts L sz)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ShapePreFacts L sz := by
  have f20 := cuda_param_off hC "mK.shape[1]"  p1Name 4  20 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f28 := cuda_param_off hC "mK.shape[3]"  p1Name 12 28 (.int .w32 true) (params[1]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f32 := cuda_param_off hC "mV.shape[0]"  p2Name 0  32 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f40 := cuda_param_off hC "mV.shape[2]"  p2Name 8  40 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f44 := cuda_param_off hC "mV.shape[3]"  p2Name 12 44 (.int .w32 true) (params[2]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f48 := cuda_param_off hC "mdO.shape[0]" p3Name 0  48 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f52 := cuda_param_off hC "mdO.shape[1]" p3Name 4  52 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f56 := cuda_param_off hC "mdO.shape[2]" p3Name 8  56 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f60 := cuda_param_off hC "mdO.shape[3]" p3Name 12 60 (.int .w32 true) (params[3]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f64 := cuda_param_off hC "mdK.shape[0]" p4Name 0  64 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f68 := cuda_param_off hC "mdK.shape[1]" p4Name 4  68 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f72 := cuda_param_off hC "mdK.shape[2]" p4Name 8  72 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f76 := cuda_param_off hC "mdK.shape[3]" p4Name 12 76 (.int .w32 true) (params[4]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f80 := cuda_param_off hC "mdV.shape[0]" p5Name 0  80 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f84 := cuda_param_off hC "mdV.shape[1]" p5Name 4  84 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f88 := cuda_param_off hC "mdV.shape[2]" p5Name 8  88 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f92 := cuda_param_off hC "mdV.shape[3]" p5Name 12 92 (.int .w32 true) (params[5]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  simp only [Width.bits, Int.reducePow] at f20 f28 f32 f40 f44 f48 f52 f56 f60 f64 f68 f72 f76 f80 f84 f88 f92
  have hExtracted := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSh, _, _,
      _, _, _, _, _, _, _, _, _, _, _, hGrid⟩
    exact And.intro hSh hGrid
  clear hpre
  rcases hExtracted with ⟨hSh, hGrid⟩
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p0Name, p1Name, p2Name, p3Name, p4Name, p5Name,
    h_mQ_sh0_str, h_mQ_sh1_str, h_mQ_sh2_str, h_mQ_sh3_str,
    h_mK_sh0_str, h_mK_sh1_str, h_mK_sh2_str, h_mK_sh3_str,
    h_mV_sh0_str, h_mV_sh1_str, h_mV_sh2_str, h_mV_sh3_str,
    h_mdO_sh0_str, h_mdO_sh1_str, h_mdO_sh2_str, h_mdO_sh3_str,
    h_mdK_sh0_str, h_mdK_sh1_str, h_mdK_sh2_str, h_mdK_sh3_str,
    h_mdV_sh0_str, h_mdV_sh1_str, h_mdV_sh2_str, h_mdV_sh3_str,
    h_mQ_sh0_val, h_mQ_sh1_val, h_mQ_sh2_val, h_mQ_sh3_val,
    h_mK_sh0_val, h_mK_sh1_val, h_mK_sh2_val, h_mK_sh3_val,
    h_mV_sh0_val, h_mV_sh1_val, h_mV_sh2_val, h_mV_sh3_val,
    h_mdO_sh0_val, h_mdO_sh1_val, h_mdO_sh2_val, h_mdO_sh3_val,
    h_mdK_sh0_val, h_mdK_sh1_val, h_mdK_sh2_val, h_mdK_sh3_val,
    h_mdV_sh0_val, h_mdV_sh1_val, h_mdV_sh2_val, h_mdV_sh3_val,
    B.hint_0, B.hint_4, B.hint_8, B.hint_12, B.hint_16, B.hint_24, B.hint_36,
    f20.2.1, f28.2.1, f32.2.1, f40.2.1, f44.2.1, f48.2.1, f52.2.1, f56.2.1, f60.2.1,
    f64.2.1, f68.2.1, f72.2.1, f76.2.1, f80.2.1, f84.2.1, f88.2.1, f92.2.1] at hSh hGrid
  simp only [Option.isSome_some, Option.bind_some, ↓reduceIte] at hSh hGrid
  obtain ⟨_, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨_, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨_, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_K1,  hSh⟩ := of_ite_not_zero hSh
  obtain ⟨_, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨_, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK0, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK1, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK2, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV0, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV1, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV2, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨_, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨_, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dK3, hSh⟩ := of_ite_not_zero hSh
  obtain ⟨hS_dV3, hSh⟩ := of_ite_not_zero hSh
  have hS_K3 := of_ite_one_zero hSh
  clear hSh
  have hsk_s : signedBits .w32 (preSk L : ℤ) = (preSk L : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hsk_lt)
  have hHk_s : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hHk_lt)
  have hB_s  : signedBits .w32 (sz.B : ℤ) = (sz.B : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hB_lt)
  have h128_s : signedBits .w32 128 = 128 := by decide
  rw [h128_s] at hS_K1 hS_dV1
  rw [hHk_s] at hS_dK2 hS_dV2
  rw [hsk_s] at hS_dK0 hS_dV0
  rw [hB_s] at hS_K3
  have e20 := (signed32_eq_nat f20.2.2.1 f20.2.2.2 hS_K1).1
  have e28 := (signed32_eq_nat f28.2.2.1 f28.2.2.2 hS_K3).1
  have e64 := (signed32_eq_nat f64.2.2.1 f64.2.2.2 hS_dK0).1
  have e68 := (signed32_eq_signed32 f68.2.2.1 f68.2.2.2 f20.2.2.1 f20.2.2.2 hS_dK1).trans e20
  have e72 := (signed32_eq_nat f72.2.2.1 f72.2.2.2 hS_dK2).1
  have e76 := (signed32_eq_signed32 f76.2.2.1 f76.2.2.2 f28.2.2.1 f28.2.2.2 hS_dK3).trans e28
  have e80 := (signed32_eq_nat f80.2.2.1 f80.2.2.2 hS_dV0).1
  have e84 := (signed32_eq_nat f84.2.2.1 f84.2.2.2 hS_dV1).1
  have e88 := (signed32_eq_nat f88.2.2.1 f88.2.2.2 hS_dV2).1
  have e92 := (signed32_eq_signed32 f92.2.2.1 f92.2.2.2 f28.2.2.1 f28.2.2.2 hS_dV3).trans e28
  rcases hGrid with ⟨_, hGx, _, hGy, _, hGz⟩
  rw [hsk_s] at hGx; rw [hHk_s] at hGy
  have hgx : L.nctaid.x = (preSk L + 127) / 128 := by
    have htdiv : ((preSk L : ℤ) + 128 - 1).tdiv 128 = (((preSk L + 127) / 128 : ℕ) : ℤ) := by
      have h1 : (preSk L : ℤ) + 128 - 1 = ((preSk L + 127 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]; rfl
    rw [htdiv] at hGx; exact Int.ofNat.inj hGx
  have hgy : L.nctaid.y = sz.Hk := Int.ofNat.inj hGy
  have hgz : L.nctaid.z = sz.B := by rw [e28, hB_s] at hGz; exact Int.ofNat.inj hGz
  have h64 := f64.2.1; rw [e64] at h64
  have h68 := f68.2.1; rw [e68] at h68
  have h72 := f72.2.1; rw [e72] at h72
  have h76 := f76.2.1; rw [e76] at h76
  have h80 := f80.2.1; rw [e80] at h80
  have h84 := f84.2.1; rw [e84] at h84
  have h88 := f88.2.1; rw [e88] at h88
  have h92 := f92.2.1; rw [e92] at h92
  exact ⟨h64, h68, h72, h76, h80, h84, h88, h92, hgx, hgy, hgz⟩

private theorem extract_dqa_shape {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (B : BasicPreFacts L sz)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ((preSq L + 79) / 80) * 10240 < 2 ^ 31 ∧
    MemRead.intAt? L.param 984 .w32 = some ((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ) ∧
    MemRead.intAt? L.param 988 .w32 = some (sz.Hk : ℤ) ∧
    MemRead.intAt? L.param 992 .w32 = some (sz.B : ℤ) := by
  have f896  := cuda_param_off hC "mLSE"             p12Name 0  896  (.pointer (.float .fp32)) (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f904  := cuda_param_off hC "mLSE.shape[0]"    p12Name 8  904  (.int .w32 true)          (params[12]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f908  := cuda_param_off hC "mLSE.shape[1]"    p12Name 12 908  (.int .w32 true)          (params[12]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f912  := cuda_param_off hC "mLSE.shape[2]"    p12Name 16 912  (.int .w32 true)          (params[12]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f920  := cuda_param_off hC "mLSE.stride[1]"   p12Name 24 920  (.int .w64 true)          (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f928  := cuda_param_off hC "mLSE.stride[2]"   p12Name 32 928  (.int .w64 true)          (params[12]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f936  := cuda_param_off hC "mdPsum"           p13Name 0  936  (.pointer (.float .fp32)) (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f944  := cuda_param_off hC "mdPsum.shape[0]"  p13Name 8  944  (.int .w32 true)          (params[13]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f948  := cuda_param_off hC "mdPsum.shape[1]"  p13Name 12 948  (.int .w32 true)          (params[13]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f952  := cuda_param_off hC "mdPsum.shape[2]"  p13Name 16 952  (.int .w32 true)          (params[13]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f960  := cuda_param_off hC "mdPsum.stride[1]" p13Name 24 960  (.int .w64 true)          (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f968  := cuda_param_off hC "mdPsum.stride[2]" p13Name 32 968  (.int .w64 true)          (params[13]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f976  := cuda_param_off hC "mdQaccum"         p14Name 0  976  (.pointer (.float .fp32)) (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f984  := cuda_param_off hC "mdQaccum.shape[0]"  p14Name 8  984  (.int .w32 true)        (params[14]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f988  := cuda_param_off hC "mdQaccum.shape[1]"  p14Name 12 988  (.int .w32 true)        (params[14]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f992  := cuda_param_off hC "mdQaccum.shape[2]"  p14Name 16 992  (.int .w32 true)        (params[14]'(by decide)) .w32 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1000 := cuda_param_off hC "mdQaccum.stride[1]" p14Name 24 1000 (.int .w64 true)        (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1008 := cuda_param_off hC "mdQaccum.stride[2]" p14Name 32 1008 (.int .w64 true)        (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  simp only [Width.bits, Int.reducePow] at f896 f904 f908 f912 f920 f928 f936 f944 f948 f952 f960 f968 f976 f984 f988 f992 f1000 f1008
  have hLseSh := by
    dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttentionBackwardSm90_spec,
      Spec.TensorLayout.withBox, Spec.TensorLayout.withBuffer, Spec.Lowering.lower] at hpre
    rcases hpre with ⟨_, hLow⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
    rcases hLow with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLseSh, _⟩
    exact hLseSh
  clear hpre
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    p0Name, p12Name, p13Name, p14Name,
    h_mQ_sh0_str, h_mQ_sh2_str, h_mQ_sh3_str,
    h_mLSE_sh0_str, h_mLSE_sh1_str, h_mLSE_sh2_str, h_mLSE_st1_str, h_mLSE_st2_str,
    h_mdP_sh0_str, h_mdP_sh1_str, h_mdP_sh2_str, h_mdP_st1_str, h_mdP_st2_str,
    h_mdQa_sh0_str, h_mdQa_sh1_str, h_mdQa_sh2_str, h_mdQa_st1_str, h_mdQa_st2_str,
    h_mQ_sh0_val, h_mQ_sh2_val, h_mQ_sh3_val,
    h_mLSE_sh0_val, h_mLSE_sh1_val, h_mLSE_sh2_val, h_mLSE_st1_val, h_mLSE_st2_val,
    h_mdP_sh0_val, h_mdP_sh1_val, h_mdP_sh2_val, h_mdP_st1_val, h_mdP_st2_val,
    h_mdQa_sh0_val, h_mdQa_sh1_val, h_mdQa_sh2_val, h_mdQa_st1_val, h_mdQa_st2_val,
    B.hint_0, B.hint_8, B.hint_12,
    f896.2.1, f904.2.1, f908.2.1, f912.2.1, f920.2.1, f928.2.1,
    f936.2.1, f944.2.1, f948.2.1, f952.2.1, f960.2.1, f968.2.1,
    f976.2.1, f984.2.1, f988.2.1, f992.2.1, f1000.2.1, f1008.2.1] at hLseSh
  simp only [Option.isSome_some, Option.bind_some, ↓reduceIte] at hLseSh
  obtain ⟨hL0, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨_, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨_, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨_, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hA2, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨_, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨_, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hA1, hLseSh⟩ := of_ite_not_zero hLseSh
  obtain ⟨hA0, _⟩ := of_ite_not_zero hLseSh
  clear hLseSh
  have hsq_s : signedBits .w32 (preSq L : ℤ) = (preSq L : ℤ) := signedBits_w32_of_lt (by have := B.hsq_lt; omega)
  have hHk_s : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) := signedBits_w32_of_lt (by have := B.hHk_lt; omega)
  have hB_s  : signedBits .w32 (sz.B : ℤ) = (sz.B : ℤ) := signedBits_w32_of_lt (by have := B.hB_lt; omega)
  rw [hsq_s] at hL0
  have htdiv80 : ((preSq L : ℤ) + 80 - 1).tdiv 80 * 80 = (((preSq L + 79) / 80 * 80 : ℕ) : ℤ) := by
    have h1 : (preSq L : ℤ) + 80 - 1 = ((preSq L + 79 : ℕ) : ℤ) := by omega
    rw [h1, Int.tdiv_eq_ediv_of_nonneg (by omega)]; push_cast; rfl
  rw [htdiv80] at hL0
  rw [hHk_s] at hA1; rw [hB_s] at hA2; rw [hL0] at hA0
  have e992 := signed32_eq_nat f992.2.2.1 f992.2.2.2 hA2
  have e988 := signed32_eq_nat f988.2.2.1 f988.2.2.2 hA1
  have hA0' : signedBits .w32 (paramInt L 984 .w32) = (((preSq L + 79) / 80 * 10240 : ℕ) : ℤ) := by
    rw [hA0]; push_cast; ring
  have e984 := signed32_eq_nat f984.2.2.1 f984.2.2.2 hA0'
  have h984 := f984.2.1; rw [e984.1] at h984
  have h988 := f988.2.1; rw [e988.1] at h988
  have h992 := f992.2.1; rw [e992.1] at h992
  exact ⟨e984.2, h984, h988, h992⟩

private theorem extract_concrete_pre {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hC : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    ConcretePreFacts L M₀ sz := by
  have B := extract_basic_facts hC hpre
  have S := extract_shape_facts hC B hpre
  obtain ⟨hnb_bound, hint_984, hint_988, hint_992⟩ := extract_dqa_shape hC B hpre
  have f976  := cuda_param_off hC "mdQaccum"           p14Name 0  976  (.pointer (.float .fp32)) (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1000 := cuda_param_off hC "mdQaccum.stride[1]" p14Name 24 1000 (.int .w64 true)          (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  have f1008 := cuda_param_off hC "mdQaccum.stride[2]" p14Name 32 1008 (.int .w64 true)          (params[14]'(by decide)) .w64 rfl (List.getElem_mem _) rfl rfl rfl (fun _ h => nomatch h)
  simp only [Width.bits, Int.reducePow] at f976 f1000 f1008
  dsimp only [memSpec, MemSpec.of] at hSp
  obtain ⟨_, _, _, _, _, hall⟩ := hSp
  have ⟨_, _, _, htmaps, _, _, hobuf⟩ := hall sz s i hpre
  obtain ⟨_, ht_out⟩ := htmaps _ rfl
  dsimp only [FlashAttentionBackwardSm90_spec] at ht_out
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_out
  rcases ht_out with ⟨_, h_mdK_map, h_mdV_map⟩
  have hsk_s  : signedBits .w32 (preSk L : ℤ) = (preSk L : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hsk_lt)
  have hHk_s  : signedBits .w32 (sz.Hk : ℤ) = (sz.Hk : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hHk_lt)
  have hB_s   : signedBits .w32 (sz.B : ℤ) = (sz.B : ℤ) := signedBits_w32_of_lt (by exact_mod_cast B.hB_lt)
  have h128_s : signedBits .w32 128 = 128 := by decide
  have hmdK : 0 < sz.B → Tma4Info L 640 128 (preSk L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mdK_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_k]; exact B.hsk_pos⟩, ⟨0, B.hHk_pos⟩,
        ⟨0, by rw [B.hD]; decide⟩, ⟨⟩⟩
      "mdK" rfl p10Name 0 (.float .bf16) rfl (params[10]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p4Name,
      h_mdK_ex0_str, h_mdK_ex1_str, h_mdK_ex2_str, h_mdK_ex3_str,
      h_mdK_ex0_val, h_mdK_ex1_val, h_mdK_ex2_val, h_mdK_ex3_val,
      S.hint_64, S.hint_68, S.hint_72, S.hint_76, h128_s, hsk_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  have hmdV : 0 < sz.B → Tma4Info L 768 128 (preSk L) sz.Hk sz.B := fun hBpos => by
    have hv := h_mdV_map.1 _ rfl
      ⟨⟨0, hBpos⟩, ⟨0, by rw [B.hseq_k]; exact B.hsk_pos⟩, ⟨0, B.hHk_pos⟩,
        ⟨0, by rw [B.hDv]; decide⟩, ⟨⟩⟩
      "mdV" rfl p11Name 0 (.float .bf16) rfl (params[11]'(by decide)) (List.getElem_mem _) rfl
    obtain ⟨m, hm_eq, helem, _, _, hext⟩ := hv
    have hext' := hext _ rfl
    simp only [List.map_cons, List.map_nil] at hext'
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p5Name,
      h_mdV_ex0_str, h_mdV_ex1_str, h_mdV_ex2_str, h_mdV_ex3_str,
      h_mdV_ex0_val, h_mdV_ex1_val, h_mdV_ex2_val, h_mdV_ex3_val,
      S.hint_80, S.hint_84, S.hint_88, S.hint_92, h128_s, hsk_s, hHk_s, hB_s,
      Option.bind_some, SrcValue.toInt] at hext'
    simp only [Option.isSome_some, ↓reduceIte] at hext'
    exact tma4_of_mapLaid hT hm_eq helem hext'
  exact ⟨B.hsq_pos, B.hsq_lt, B.hsk_pos, B.hsk_lt, B.hD, B.hDv, B.hHk_pos, B.hHk_lt, B.hG, B.hB_lt,
    B.hseq_q, B.hseq_k, hnb_bound, S.hgx, S.hgy, S.hgz, B.hload_0,
    f976.1, f976.2.1, f976.2.2.1, f976.2.2.2, hint_984, hint_988, hint_992,
    f1000.1, f1000.2.1, f1000.2.2.1, f1000.2.2.2,
    f1008.1, f1008.2.1, f1008.2.2.1, f1008.2.2.2, hmdK, hmdV, hobuf⟩

/-! ## 3. Output Cell & Buffer Cell Bridges (`mdK`, `mdV`, `mdQaccum`) -/

private theorem mdK_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz) {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 640 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {b j g d : ℕ} (hb : b < sz.B) (hj : j < preSk L) (hg : g < sz.Hk) (hd : d < 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      ((m.base : ℤ) + (d : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) +
        (g : ℤ) * (s1 : ℤ) + (b : ℤ) * (s2 : ℤ)) .w16 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashAttentionBackwardSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.head _), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, by rw [F.hseq_k]; exact hj⟩, ⟨g, hg⟩, ⟨d, by rw [F.hD]; exact hd⟩, ⟨⟩⟩,
    .float .bf16, ?_, rfl⟩
  dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.TensorLayout.withBox,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at,
    GetElem.getElem, Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  simp only [cast_eq, Option.map_some]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p10Name,
    TensorLayout.withBox,
    h_mdK_st0_str, h_mdK_st1_str, h_mdK_st2_str, h_mdK_st3_str,
    h_mdK_st0_val, h_mdK_st1_val, h_mdK_st2_val, h_mdK_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (j : ℤ) * e0 + (g : ℤ) * e1 + (b : ℤ) * e2

private theorem mdV_outputCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz) {m : TensorMap} {s0 s1 s2 : ℕ}
    (hm : L.tmaps 768 = some m) (hs : m.strides = [s0, s1, s2])
    (hs0 : s0 % 16 = 0) (hs1 : s1 % 16 = 0) (hs2 : s2 % 16 = 0)
    {b j g e : ℕ} (hb : b < sz.B) (hj : j < preSk L) (hg : g < sz.Hk) (he : e < 128) :
    OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀
      ((m.base : ℤ) + (e : ℤ) * 2 + (j : ℤ) * (s0 : ℤ) +
        (g : ℤ) * (s1 : ℤ) + (b : ℤ) * (s2 : ℤ)) .w16 := by
  dsimp only [OutputCell, memSpec, MemSpec.of, FlashAttentionBackwardSm90_spec]
  refine ⟨_, rfl, _, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, rfl,
    ⟨⟨b, hb⟩, ⟨j, by rw [F.hseq_k]; exact hj⟩, ⟨g, hg⟩, ⟨e, by rw [F.hDv]; exact he⟩, ⟨⟩⟩,
    .float .bf16, ?_, rfl⟩
  dsimp (config := { instances := true }) only [Spec.TensorLayout.of, Spec.TensorLayout.withBox,
    Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.Shape.getElem_eq_at,
    GetElem.getElem, Spec.Shape.at, Spec.HasShape.shape_dim, Spec.HasShape.shape_scalar]
  simp only [cast_eq, Option.map_some]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p11Name,
    TensorLayout.withBox,
    h_mdV_st0_str, h_mdV_st1_str, h_mdV_st2_str, h_mdV_st3_str,
    h_mdV_st0_val, h_mdV_st1_val, h_mdV_st2_val, h_mdV_st3_val, hm, hs]
  simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq, SrcValue.pointer.injEq, and_true]
  have e0 : ((s0 / 2 : ℕ) : ℤ) * 2 = (s0 : ℤ) := by omega
  have e1 : ((s1 / 2 : ℕ) : ℤ) * 2 = (s1 : ℤ) := by omega
  have e2 : ((s2 / 2 : ℕ) : ℤ) * 2 = (s2 : ℤ) := by omega
  linear_combination (j : ℤ) * e0 + (g : ℤ) * e1 + (b : ℤ) * e2

private theorem rank3_of_binding {name : String}
    (h0 : (binding (name ++ ".shape[0]")).isSome = true)
    (h1 : (binding (name ++ ".shape[1]")).isSome = true)
    (h2 : (binding (name ++ ".shape[2]")).isSome = true)
    (h3 : (binding (name ++ ".shape[3]")).isSome = false) :
    ((List.range 8).takeWhile fun k => (binding (name ++ ".shape[" ++ toString k ++ "]")).isSome).length = 3 := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hr]; simp only [List.takeWhile_cons]
  have s0 : name ++ ".shape[" ++ toString (0 : ℕ) ++ "]" = name ++ ".shape[0]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  have s1 : name ++ ".shape[" ++ toString (1 : ℕ) ++ "]" = name ++ ".shape[1]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  have s2 : name ++ ".shape[" ++ toString (2 : ℕ) ++ "]" = name ++ ".shape[2]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  have s3 : name ++ ".shape[" ++ toString (3 : ℕ) ++ "]" = name ++ ".shape[3]" := by
    simp only [toString, Nat.repr, String.append_assoc]; rfl
  simp only [s0, s1, s2, s3, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil]

private theorem mdQaccum_outputBufferCell {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    (F : ConcretePreFacts L M₀ sz) {flat h b : ℕ}
    (hflat : flat < ((preSq L + 79) / 80) * 10240) (hh : h < sz.Hk) (hb : b < sz.B) :
    OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L
      (paramInt L 976 .w64 + ((flat : ℤ) + (h : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
        (b : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) .w32 := by
  dsimp only [OutputBufferCell, memSpec, MemSpec.of, FlashAttentionBackwardSm90_spec]
  refine ⟨_, rfl, _, List.Mem.head _, ?_⟩
  have hnb_lt := F.hnb_bound; have hHk_lt := F.hHk_lt; have hB_lt := F.hB_lt
  have hdims : bufferDims binding params L "mdQaccum" =
      some [(((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ), 1),
            ((sz.Hk : ℤ), signedBits .w64 (paramInt L 1000 .w64)),
            ((sz.B : ℤ), signedBits .w64 (paramInt L 1008 .w64))] := by
    unfold bufferDims
    have hrank := rank3_of_binding (name := "mdQaccum")
      (by rw [show "mdQaccum" ++ ".shape[0]" = "mdQaccum.shape[0]" from rfl, h_mdQa_sh0_val]; rfl)
      (by rw [show "mdQaccum" ++ ".shape[1]" = "mdQaccum.shape[1]" from rfl, h_mdQa_sh1_val]; rfl)
      (by rw [show "mdQaccum" ++ ".shape[2]" = "mdQaccum.shape[2]" from rfl, h_mdQa_sh2_val]; rfl)
      (by rw [show "mdQaccum" ++ ".shape[3]" = "mdQaccum.shape[3]" from rfl, h_mdQa_sh3_none]; rfl)
    rw [hrank]; simp only [Nat.reduceEqDiff, ↓reduceIte, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.mapM_cons, List.mapM_nil, Option.pure_def,
      Option.bind_eq_bind]
    have hs0 : srcVar binding params L "mdQaccum.shape[0]" = some (.int ((((preSq L + 79) / 80) * 10240 : ℕ) : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_sh0_val, F.hint_984]
      rw [signedBits_w32_of_lt (by exact_mod_cast hnb_lt)]
    have hs1 : srcVar binding params L "mdQaccum.shape[1]" = some (.int (sz.Hk : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_sh1_val, F.hint_988]
      rw [signedBits_w32_of_lt (by exact_mod_cast hHk_lt)]
    have hs2 : srcVar binding params L "mdQaccum.shape[2]" = some (.int (sz.B : ℤ)) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_sh2_val, F.hint_992]
      rw [signedBits_w32_of_lt (by exact_mod_cast hB_lt)]
    have ht0 : srcVar binding params L "mdQaccum.stride[0]" = some (.int 1) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_st0_val]
    have ht1 : srcVar binding params L "mdQaccum.stride[1]" = some (.int (signedBits .w64 (paramInt L 1000 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_st1_val, F.hint_1000]
    have ht2 : srcVar binding params L "mdQaccum.stride[2]" = some (.int (signedBits .w64 (paramInt L 1008 .w64))) := by
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, h_mdQa_st2_val, F.hint_1008]
    have hs0' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 0 ++ "]") = _ := hs0
    have hs1' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 1 ++ "]") = _ := hs1
    have hs2' : srcVar binding params L ("mdQaccum.shape[" ++ Nat.repr 2 ++ "]") = _ := hs2
    have ht0' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 0 ++ "]") = _ := ht0
    have ht1' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 1 ++ "]") = _ := ht1
    have ht2' : srcVar binding params L ("mdQaccum.stride[" ++ Nat.repr 2 ++ "]") = _ := ht2
    simp [hs0', hs1', hs2', ht0', ht1', ht2', SrcValue.toInt]
  have hbase : srcVar binding params L "mdQaccum" = some (.pointer (paramInt L 976 .w64) (.float .fp32)) := by
    lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, p14Name, F.hint_976]
  refine Or.inl ⟨"mdQaccum", rfl, paramInt L 976 .w64, .float .fp32, hbase, rfl, _, hdims,
    [(flat : ℤ), (h : ℤ), (b : ℤ)], ?_, ?_⟩
  · exact List.Forall₂.cons ⟨by omega, by omega⟩
      (List.Forall₂.cons ⟨by omega, by omega⟩
        (List.Forall₂.cons ⟨by omega, by omega⟩ List.Forall₂.nil))
  · simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil, Width.bytes]
    ring

/-! ## 4. Loop 316 & Term Evaluation Lemmas -/

private theorem eval_var {env : Var → Option ℤ} {v : Var} {z : ℤ}
    (h : env v = some z) : (SymTerm.var v).eval env = some z := h

private theorem eval_app1 {env : Var → Option ℤ} {f : Fn1} {a : SymTerm} {za : ℤ}
    (ha : a.eval env = some za) :
    (SymTerm.app1 f a).eval env = f.evalIn env za := by
  unfold SymTerm.eval; rw [ha]; rfl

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

private theorem eval_cvt_u32_u64 {env : Var → Option ℤ} {t : SymTerm} {z : ℤ}
    (ht : t.eval env = some z) (h0 : 0 ≤ z) (h1 : z < 2 ^ 32) :
    (SymTerm.app1 (.cvt false .w32 false .w64 .w64) t).eval env = some z := by
  rw [eval_app1 ht]
  simp only [Fn1.evalIn, Fn1.eval, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte, Option.some.injEq]
  rw [Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega)]

private theorem magic_div80 (sq : ℕ) (hsq : sq < 2 ^ 31) :
    ((sq : ℤ) * 1717986919 / 2 ^ 32) / 2 ^ 5 = ((sq / 80 : ℕ) : ℤ) := by
  have hdecomp : (sq : ℤ) = 80 * ((sq / 80 : ℕ) : ℤ) + ((sq % 80 : ℕ) : ℤ) := by omega
  have hq : (sq / 80 : ℕ) < 26843546 := by omega
  have hr : (sq % 80 : ℕ) < 80 := Nat.mod_lt sq (by decide)
  have h1 : ((sq : ℤ) * 1717986919 / 2 ^ 32) / 2 ^ 5 = (sq : ℤ) * 1717986919 / 2 ^ 37 := by omega
  rw [h1, hdecomp]
  have h2 : (80 * ((sq / 80 : ℕ) : ℤ) + ((sq % 80 : ℕ) : ℤ)) * 1717986919 =
      ((sq / 80 : ℕ) : ℤ) * 2 ^ 37 + (48 * ((sq / 80 : ℕ) : ℤ) + ((sq % 80 : ℕ) : ℤ) * 1717986919) := by ring
  rw [h2]; omega

private theorem eval_t2 {env : Var → Option ℤ} {sq : ℕ}
    (hsq_pos : 0 < sq) (hsq_lt : sq < 2 ^ 31)
    (hp0 : env (.param 0 .w32) = some (sq : ℤ)) :
    t2.eval env = some (((sq + 79) / 80 : ℕ) : ℤ) := by
  set nb : ℕ := (sq + 79) / 80
  have hnb_lt : nb < 2 ^ 31 := by dsimp [nb]; omega
  have ht0_nn : 0 ≤ (sq : ℤ) * 1717986919 / 2 ^ 32 := Int.ediv_nonneg (by omega) (by decide)
  have ht0_lt : (sq : ℤ) * 1717986919 / 2 ^ 32 < 2 ^ 31 := by
    have : (sq : ℤ) * 1717986919 < 2 ^ 31 * 2 ^ 32 := by nlinarith
    omega
  have ht0 : t0.eval env = some ((sq : ℤ) * 1717986919 / 2 ^ 32) := by
    unfold t0
    rw [eval_app2 (eval_var hp0) rfl]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by decide),
        Int.emod_eq_of_lt ht0_nn (by omega)]
  have hshr5 : (SymTerm.app2 (.shr ⟨.s, .w32⟩) t0 (.const 5)).eval env = some ((sq / 80 : ℕ) : ℤ) := by
    rw [eval_app2 ht0 rfl]
    simp only [Fn2.eval, ITy.read, Width.bits, ↓reduceIte, show min (5 : ℤ).toNat 32 = 5 from rfl, Option.some.injEq]
    rw [toSigned_eq_self (w := .w32) ht0_nn (by simp [Width.bits]; omega),
        magic_div80 sq hsq_lt, Int.emod_eq_of_lt (by omega) (by omega)]
  have hshr31 : (SymTerm.app2 (.shr ⟨.u, .w32⟩) t0 (.const 31)).eval env = some 0 := by
    rw [eval_app2 ht0 rfl]
    simp only [Fn2.eval, ITy.read, Width.bits, show (Basic.u = Basic.s) = False from by decide,
      ↓reduceIte, show min (31 : ℤ).toNat 32 = 31 from rfl, Option.some.injEq]
    have h0 : (sq : ℤ) * 1717986919 / 2 ^ 32 / 2 ^ 31 = 0 := by omega
    rw [h0]; rfl
  have ht1 : t1.eval env = some ((sq / 80 : ℕ) : ℤ) := by
    unfold t1
    rw [eval_app2 hshr5 hshr31]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by decide), add_zero,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have hgt : (SymTerm.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295)).eval env = some 1 := by
    rw [eval_app2 (eval_var hp0) rfl]
    simp only [Fn2.eval, ITy.read, ↓reduceIte, Option.some.injEq]
    rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        show toSigned .w32 4294967295 = -1 from by decide]
    simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
  have hmul80 : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80)).eval env = some (((sq / 80) * 80 : ℕ) : ℤ) := by
    rw [eval_app2 ht1 rfl]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by decide)]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hne : (SymTerm.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32))
      (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80))).eval env = some (if sq % 80 ≠ 0 then 1 else 0) := by
    rw [eval_app2 (eval_var hp0) hmul80]
    simp only [Fn2.eval, ITy.read, show (Basic.b = Basic.s) = False from by decide, ↓reduceIte,
      Cmp.eval, bne_iff_ne, ne_eq, decide_eq_true_eq, Option.some.injEq]
    split_ifs <;> omega
  have hand : (SymTerm.app2 (.pbin .and)
      (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295))
      (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32)) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80)))).eval env =
      some (if sq % 80 ≠ 0 then 1 else 0) := by
    rw [eval_app2 hgt hne]
    simp only [Fn2.eval]; by_cases h : sq % 80 ≠ 0 <;> simp [h]
  have hselp : (SymTerm.app3 .selp
      (.app2 (.pbin .and)
        (.app2 (.setp .gt ⟨.s, .w32⟩) (.var (.param 0 .w32)) (.const 4294967295))
        (.app2 (.setp .ne ⟨.b, .w32⟩) (.var (.param 0 .w32)) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) t1 (.const 80))))
      (.const 1) (.const 0)).eval env = some (if sq % 80 ≠ 0 then 1 else 0) := by
    rw [eval_app3 hand rfl rfl]
    simp only [Fn3.eval]; by_cases h : sq % 80 ≠ 0 <;> simp [h]
  unfold t2
  rw [eval_app2 ht1 hselp]
  simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
  rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
      toSigned_eq_self (w := .w32) (by split_ifs <;> omega) (by simp [Width.bits]; split_ifs <;> omega)]
  have hnb_eq : ((sq / 80 : ℕ) : ℤ) + (if sq % 80 ≠ 0 then 1 else 0) = (nb : ℤ) := by
    dsimp [nb]; split_ifs <;> omega
  rw [hnb_eq, Int.emod_eq_of_lt (by omega) (by omega)]

private theorem eval_dqa_addrs {L : Launch 𝕜} {env : Var → Option ℤ} {cy cz k nb : ℕ}
    (hcy_lt : cy < 2 ^ 31) (hcz_lt : cz < 2 ^ 31)
    (hk_lt : k < nb) (hnb_b : nb * 10240 < 2 ^ 31)
    (hcy : env (.sreg .ctaidY) = some (cy : ℤ))
    (hcz : env (.sreg .ctaidZ) = some (cz : ℤ))
    (hit : env (.iter 1) = some (k : ℤ))
    (hp976 : env (.param 976 .w64) = some (paramInt L 976 .w64))
    (hp1000 : env (.param 1000 .w64) = some (paramInt L 1000 .w64))
    (hp1008 : env (.param 1008 .w64) = some (paramInt L 1008 .w64)) :
    dqaAddr0.eval env = some ((paramInt L 976 .w64 + (((k * 10240 : ℕ) : ℤ) +
      (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) % 2 ^ 64) ∧
    dqaAddr1.eval env = some ((paramInt L 976 .w64 + (((k * 10240 + 5120 : ℕ) : ℤ) +
      (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) % 2 ^ 64) := by
  have hk_mul_lt : k * 10240 < 2 ^ 31 := by
    have : (k + 1) * 10240 ≤ nb * 10240 := Nat.mul_le_mul_right 10240 hk_lt
    omega
  have hcvt_cy : (SymTerm.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY))).eval env = some (cy : ℤ) :=
    eval_cvt_u32_u64 (eval_var hcy) (by omega) (by omega)
  have hcvt_cz : (SymTerm.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))).eval env = some (cz : ℤ) :=
    eval_cvt_u32_u64 (eval_var hcz) (by omega) (by omega)
  have hr588 : r588Inv.eval env = some ((k * 10240 : ℕ) : ℤ) := by
    unfold r588Inv
    rw [eval_app2 (eval_var hit) rfl]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by decide)]
    push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hmw : (SymTerm.app2 (.mulWide ⟨.u, .w32⟩) r588Inv (.const 4)).eval env =
      some (((k * 10240 : ℕ) : ℤ) * 4) := by
    rw [eval_app2 hr588 rfl]
    simp only [Fn2.eval, ITy.read, Width.bits, show (Basic.u = Basic.s) = False from by decide,
      show (Width.w32 = Width.w64) = False from by decide, ↓reduceIte, Option.some.injEq]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  have hmulZ : (SymTerm.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 1008 .w64))
      (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ)))).eval env =
      some ((toSigned .w64 (paramInt L 1008 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) := by
    rw [eval_app2 (eval_var hp1008) hcvt_cz]
    simp [Fn2.eval, IBin.eval, ITy.read, Width.bits]
  have hmadY : (SymTerm.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 1000 .w64))
      (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 1008 .w64))
        (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))))).eval env =
      some ((paramInt L 1000 .w64 * (cy : ℤ) +
        (toSigned .w64 (paramInt L 1008 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64) := by
    rw [eval_app3 (eval_var hp1000) hcvt_cy hmulZ]
    simp [Fn3.eval, Width.bits]
  have hshl2 : (SymTerm.app2 (.shl ⟨.b, .w64⟩)
      (.app3 (.madLo ⟨.s, .w64⟩) (.var (.param 1000 .w64))
        (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidY)))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 1008 .w64))
          (.app1 (.cvt false .w32 false .w64 .w64) (.var (.sreg .ctaidZ))))) (.const 2)).eval env =
      some (((paramInt L 1000 .w64 * (cy : ℤ) +
        (toSigned .w64 (paramInt L 1008 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64 * 4) % 2 ^ 64) := by
    rw [eval_app2 hmadY rfl]
    simp [Fn2.eval, ITy.read, Width.bits]
  have hts_mod : ∀ x : ℤ, toSigned .w64 x ≡ x [ZMOD (2 ^ 64 : ℤ)] := fun x => toSigned_emod .w64 x
  have hsb_mod : ∀ x : ℤ, signedBits .w64 x ≡ x [ZMOD (2 ^ 64 : ℤ)] := fun x => by
    rw [signedBits_eq_toSigned]; exact toSigned_emod .w64 x
  have hmod_self : ∀ x : ℤ, x % (2 ^ 64 : ℤ) ≡ x [ZMOD (2 ^ 64 : ℤ)] := fun x => Int.mod_modEq x (2 ^ 64)
  have hbase_ev : dqaBase.eval env = some ((paramInt L 976 .w64 +
      ((cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
       (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) % 2 ^ 64) := by
    unfold dqaBase
    rw [eval_app2 (eval_var hp976) hshl2]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    change _ ≡ _ [ZMOD (2 ^ 64 : ℤ)]
    have h1 : (toSigned .w64 (paramInt L 1008 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64 ≡
        (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ toSigned .w64 (paramInt L 1008 .w64) * toSigned .w64 (cz : ℤ) [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ paramInt L 1008 .w64 * (cz : ℤ) [ZMOD 2 ^ 64] := (hts_mod _).mul (hts_mod _)
        _ ≡ signedBits .w64 (paramInt L 1008 .w64) * (cz : ℤ) [ZMOD 2 ^ 64] := (hsb_mod _).symm.mul_right _
        _ = (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64) := by ring
    have h2 : (paramInt L 1000 .w64 * (cy : ℤ) +
          (toSigned .w64 (paramInt L 1008 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64) % 2 ^ 64 ≡
        (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64) [ZMOD (2 ^ 64 : ℤ)] := by
      calc _ ≡ paramInt L 1000 .w64 * (cy : ℤ) +
            (toSigned .w64 (paramInt L 1008 .w64) * toSigned .w64 (cz : ℤ)) % 2 ^ 64 [ZMOD 2 ^ 64] := hmod_self _
        _ ≡ signedBits .w64 (paramInt L 1000 .w64) * (cy : ℤ) +
            (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64) [ZMOD 2 ^ 64] := ((hsb_mod _).symm.mul_right _).add h1
        _ = _ := by ring
    exact (hts_mod _).add ((hts_mod _).trans ((hmod_self _).trans (h2.mul_right 4)))
  have haddr0 : dqaAddr0.eval env = some ((paramInt L 976 .w64 + (((k * 10240 : ℕ) : ℤ) +
      (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) % 2 ^ 64) := by
    unfold dqaAddr0
    rw [eval_app2 hbase_ev hmw]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    change _ ≡ _ [ZMOD (2 ^ 64 : ℤ)]
    calc _ ≡ (paramInt L 976 .w64 +
          ((cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
           (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) +
          ((k * 10240 : ℕ) : ℤ) * 4 [ZMOD 2 ^ 64] := ((hts_mod _).trans (hmod_self _)).add (hts_mod _)
      _ = _ := by ring
  have haddr1 : dqaAddr1.eval env = some ((paramInt L 976 .w64 + (((k * 10240 + 5120 : ℕ) : ℤ) +
      (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
      (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) % 2 ^ 64) := by
    unfold dqaAddr1
    rw [eval_app2 haddr0 rfl]
    simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
    change _ ≡ _ [ZMOD (2 ^ 64 : ℤ)]
    calc _ ≡ (paramInt L 976 .w64 + (((k * 10240 : ℕ) : ℤ) +
          (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
          (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4) + 20480 [ZMOD 2 ^ 64] :=
            ((hts_mod _).trans (hmod_self _)).add (hts_mod _)
      _ = _ := by push_cast; ring
  exact ⟨haddr0, haddr1⟩

private theorem load_valid_trivial {site : Nat} {pc : List SymTerm} {c : ℤ}
    {cs : List SymTerm} {g4 : Bool} {env : Var → Option ℤ} {L : Launch 𝕜}
    {AW : Addr → Width → Prop} :
    (SymTmaOp.load site pc (.const c) cs g4).Valid env L AW (fun _ _ => True) := by
  intro _
  refine ⟨c, rfl, fun xs _ _ m _ _ => ?_⟩
  cases g4 <;> simp

private theorem dim3_pos_lt {d : Dim3} {k : ℕ} (hk : k < d.size) :
    (d.pos k).x < d.x ∧ (d.pos k).y < d.y ∧ (d.pos k).z < d.z := by
  have hx : 0 < d.x := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h; simp [Dim3.size, h] at hk
  have hy : 0 < d.y := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h; simp [Dim3.size, h] at hk
  have hxy : 0 < d.x * d.y := Nat.mul_pos hx hy
  refine ⟨Nat.mod_lt _ hx, Nat.mod_lt _ hy, ?_⟩
  simp only [Dim3.pos, Dim3.size] at hk ⊢
  exact (Nat.div_lt_iff_lt_mul hxy).mpr (by rw [Nat.mul_comm]; exact hk)

/-! ## 5. End-to-End Concrete `SGridStep*` Global Frame & Footprint Soundness -/

set_option maxHeartbeats 1600000 in
/-- End-to-end concrete multi-CTA `SGridStep*` global frame & footprint soundness theorem
for FlashAttention-4 `FlashAttentionBackwardSm90` (`sm90`, `c5dd280e2d`). -/
theorem sgrid_frame_and_footprint {L : Launch 𝕜}
    {regs : Fin L.nctaid.size → Fin 384 → RegFile 𝕜} {M₀ : Mem 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L)
    (hT : TmaMapsFit L)
    (hBase16 : ∀ a m, L.tmaps a = some m → m.base % 16 = 0)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hm8 : M₀.CellsLe8)
    (hNoPair : ∀ a : Addr,
      (∀ sz s i, (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s i M₀ →
        ∀ p w, OutputCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L M₀ p w ∨
               OutputBufferCell ((memSpec (𝕜 := 𝕜)).spec sz) params binding L p w →
          (a : ℤ) + 8 ≤ p ∨ p + w.bytes ≤ a) →
      ∀ base d lo hi, base < a → a < base + d.bytes → M₀.rd base ≠ some ⟨d, .pair lo hi⟩)
    {g : SGridConfig 𝕜 L.nctaid.size 384}
    (hsteps : Relation.ReflTransGen (SGridStep L) (SGridConfig.init body L regs M₀) g) :
    (memSpec (𝕜 := 𝕜)).frame L M₀ (CellFnMem.of g.global) ∧
    ∀ c : Fin L.nctaid.size, ∀ op ∈ (g.ctas c).sh.inflight,
      AsyncOpAllowed (OutputOrBufCellOf L M₀) (fun _ _ => True) (stmtAsyncDsts body) op := by
  have hSp' := hSp
  dsimp only [memSpec, MemSpec.of] at hSp'
  obtain ⟨hntid, hcluster, _, _, ⟨sz₀, s₀, i₀, hpre₀⟩, hall⟩ := hSp'
  have F₀ := extract_concrete_pre hL hT hSp hpre₀
  cases hpre : fpExecPrefix (stmtAsyncDsts body) [] [] body with
  | mk rPre rest1 =>
    rcases rest1 with ⟨ts, stop, rest⟩
    cases hfp : fpExecStmt (stmtAsyncDsts body) hints rPre [] rest with
    | none =>
      have hchk := checkFp_eq
      dsimp only [fpRes] at hchk
      rw [hpre] at hchk; dsimp only at hchk; rw [hfp] at hchk
      cases stop <;> simp [checkFp] at hchk
    | some out =>
      have hchk := checkFp_eq
      dsimp only [fpRes] at hchk
      rw [hpre] at hchk; dsimp only at hchk; rw [hfp] at hchk
      cases hst : stop with
      | false => rw [hst] at hchk; simp [checkFp] at hchk
      | true =>
        rw [hst] at hchk
        simp only [checkFp, Bool.and_eq_true] at hchk
        obtain ⟨⟨hshfl_chk, hops_chk⟩, hloops_chk⟩ := hchk
        have hts_eq := eq_of_checkShfl hshfl_chk
        subst hts_eq; subst hst
        let envFn : Fin L.nctaid.size → Fin 384 → Var → Option ℤ := fun c tid v =>
          match v with
          | .sreg .ctaidX => some ((L.nctaid.pos c.val).x : ℤ)
          | .sreg .ctaidY => some ((L.nctaid.pos c.val).y : ℤ)
          | .sreg .ctaidZ => some ((L.nctaid.pos c.val).z : ℤ)
          | .sreg .tidX => some (tid.val : ℤ)
          | .param 0 .w32 => some (preSq L : ℤ)
          | .param 976 .w64 => some (paramInt L 976 .w64)
          | .param 1000 .w64 => some (paramInt L 1000 .w64)
          | .param 1008 .w64 => some (paramInt L 1008 .w64)
          | _ => none
        have hmain := sgrid_footprint_of_fpExec_shfl_noPairStraddle
          (body := body) (hints := hints) (rPre := rPre) (ts := [.unknown, shflT1, shflT1])
          (stop := true) (rest := rest) (out := out)
          (L := L) (regs := regs) (M₀ := M₀)
          (AW := OutputOrBufCellOf L M₀) (AR := fun _ _ => True)
          hpre hfp envFn ?_ ?_ hm8 ?_ hsteps
        · refine ⟨fun a hfar_mem => ?_, hmain.2⟩
          change g.global.rd a = M₀.rd a
          have hfar_aw : ∀ b w, OutputOrBufCellOf L M₀ b w → b + w.bytes ≤ a ∨ a + 8 ≤ b := by
            intro b w haw
            have h1 := hfar_mem sz₀ s₀ i₀ hpre₀ (b : ℤ) w (haw sz₀ s₀ i₀ hpre₀)
            dsimp only [Addr] at *; omega
          exact hmain.1 a hfar_aw (hNoPair a hfar_mem)
        · intro c tid
          let cx : ℕ := (L.nctaid.pos c.val).x
          let cy : ℕ := (L.nctaid.pos c.val).y
          let cz : ℕ := (L.nctaid.pos c.val).z
          let tx : ℕ := tid.val
          have ⟨hcx_lt, hcy_lt, hcz_lt⟩ := dim3_pos_lt c.isLt
          have htx_lt : tx < 384 := tid.isLt
          have hBpos : 0 < sz₀.B := by have := F₀.hgz; omega
          have hcy_lt31 : cy < 2 ^ 31 := by have := F₀.hgy; have := F₀.hHk_lt; omega
          have hcz_lt31 : cz < 2 ^ 31 := by have := F₀.hgz; have := F₀.hB_lt; omega
          have hcx_lt31 : cx < 2 ^ 31 := by have := F₀.hgx; have := F₀.hsk_lt; omega
          have hcta_param : (L.cta c.val).param = L.param := Launch.param_cta L c.val
          have hcta_ntid : (L.cta c.val).ntid = some ⟨384, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size, hntid]
          have hcta_ctaid : (L.cta c.val).ctaid = L.nctaid.pos c.val := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hcta_cluster : (L.cta c.val).cluster = ⟨1, 1, 1⟩ := by
            unfold Launch.cta; simp [hcluster, Dim3.size]
          have hEnvOk : FpEnvOk (L.cta c.val) tid.val (envFn c tid) := {
            noInit := fun _ _ => rfl
            sreg32 := fun sr _ v hv z hz => by
              cases sr <;> simp [envFn] at hz
              · subst hz
                simp [Launch.sreg, hcta_ntid, Launch.localTid, Launch.clustered, hcta_cluster,
                  Dim3.size] at hv
                rw [Nat.mod_eq_of_lt htx_lt] at hv; subst hv; exact ⟨rfl, by omega⟩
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
              · by_cases h0 : off = 0
                · subst h0; simp at hz; subst hz
                  rw [F₀.hload_0] at hv; injection hv with hv; subst hv
                  have hsq := F₀.hsq_lt
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ preSq L) (by omega : (preSq L : ℤ) < 2 ^ 32)],
                    by simp [Val.Fits, Width.bits]; omega⟩
                · simp [h0] at hz
              · by_cases h976 : off = 976
                · subst h976; simp at hz; subst hz
                  rw [F₀.hload_976] at hv; injection hv with hv; subst hv
                  refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h976_0 F₀.h976_64],
                    by simp [Val.Fits, Width.bits]; exact ⟨F₀.h976_0, F₀.h976_64⟩⟩
                · by_cases h1000 : off = 1000
                  · subst h1000; simp at hz; subst hz
                    rw [F₀.hload_1000] at hv; injection hv with hv; subst hv
                    refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h1000_0 F₀.h1000_64],
                      by simp [Val.Fits, Width.bits]; exact ⟨F₀.h1000_0, F₀.h1000_64⟩⟩
                  · by_cases h1008 : off = 1008
                    · subst h1008; simp at hz; subst hz
                      rw [F₀.hload_1008] at hv; injection hv with hv; subst hv
                      refine ⟨by simp [Val.bits?, Width.bits, Int.emod_eq_of_lt F₀.h1008_0 F₀.h1008_64],
                        by simp [Val.Fits, Width.bits]; exact ⟨F₀.h1008_0, F₀.h1008_64⟩⟩
                    · simp [h976, h1000, h1008] at hz
          }
          refine ⟨hEnvOk, ?_, ?_⟩
          · -- Top-level ops: 2 `mdV` (768), 2 `mdK` (640), 8 TMA loads
            intro op hop
            rcases mem_of_checkOps hops_chk op hop with
              ⟨site, pc, cs, add, rfl⟩ | ⟨site, pc, cs, add, rfl⟩ | ⟨site, pc, kc, cs, g4, rfl⟩
            · -- `mdV` 4D TMA store (`tm = .const 768`)
              intro _
              refine ⟨768, rfl, fun xs _ _ m hm hwf hlen => ?_⟩
              have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by unfold Launch.cta; simp [hcluster, Dim3.size]
              rw [hcta_tmaps] at hm
              obtain ⟨mv, hmv, helem, hdims, _, _, s0, s1, s2, hstr, hs0, _, hs1, _, hs2, _⟩ := F₀.hmdV hBpos
              have hmeq : m = mv := Option.some.inj (hm.symm.trans hmv)
              subst hmeq
              have hboxlen : m.box.length = 4 := by
                unfold TensorMap.wellFormed at hwf
                simp only [Bool.and_eq_true, beq_iff_eq, hdims, List.length_cons, List.length_nil] at hwf
                exact hwf.1.1.1.1.1.1.2
              match hbox : m.box with
              | [b0, b1, b2, b3] =>
                rw [hdims] at hlen
                match xs with
                | [x0, x1, x2, x3] =>
                  refine ⟨by simp [helem, Width.bytes], fun idx _ a hpl => ?_⟩
                  obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, ha⟩ :=
                    TensorMap.place_fst_eq_4d hdims hstr hbox hpl
                  rw [helem] at ha ⊢; simp only [Width.bytes] at ha ⊢
                  have hbase16 := hBase16 768 m hmv
                  refine ⟨fun sz' s' i' hpre' => Or.inl ?_, ?_⟩
                  · have F' := extract_concrete_pre hL hT hSp hpre'
                    have hBpos' : 0 < sz'.B := by have := F'.hgz; omega
                    obtain ⟨m', hm', _, hdims', _, _, s0', s1', s2', hstr', hs0', _, hs1', _, hs2', _⟩ := F'.hmdV hBpos'
                    have hm_eq : m = m' := Option.some.inj (hmv.symm.trans hm')
                    subst hm_eq
                    have hHk_eq : sz'.Hk = sz₀.Hk := by
                      have := hdims'.symm.trans hdims
                      simp only [List.cons.injEq] at this; exact this.2.2.1
                    have hB_eq : sz'.B = sz₀.B := by
                      have := hdims'.symm.trans hdims
                      simp only [List.cons.injEq] at this; exact this.2.2.2.1
                    have hs_eq : s0' = s0 ∧ s1' = s1 ∧ s2' = s2 := by
                      have := hstr'.symm.trans hstr
                      simp only [List.cons.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
                    have ha' : (a : ℤ) = (m.base : ℤ) +
                        (((x0 + (idx % b0 : ℕ)).toNat : ℕ) : ℤ) * 2 +
                        (((x1 + (idx / b0 % b1 : ℕ)).toNat : ℕ) : ℤ) * (s0' : ℤ) +
                        (((x2 + (idx / b0 / b1 % b2 : ℕ)).toNat : ℕ) : ℤ) * (s1' : ℤ) +
                        (((x3 + (idx / b0 / b1 / b2 % b3 : ℕ)).toNat : ℕ) : ℤ) * (s2' : ℤ) := by
                      rw [ha, hs_eq.1, hs_eq.2.1, hs_eq.2.2]; push_cast; ring
                    rw [ha']
                    exact mdV_outputCell F' hm' hstr' hs0' hs1' hs2'
                      (by rw [hB_eq]; omega) (by omega) (by rw [hHk_eq]; omega) (by omega)
                  · have hm2 : m.base % 2 = 0 :=
                      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 16) (Nat.dvd_of_mod_eq_zero hbase16))
                    have hs0_2 : s0 % 2 = 0 := by omega
                    have hs1_2 : s1 % 2 = 0 := by omega
                    have hs2_2 : s2 % 2 = 0 := by omega
                    rw [ha]; simp [Nat.add_mod, Nat.mul_mod, hm2, hs0_2, hs1_2, hs2_2]
                | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
              | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hbox] at hboxlen
            · -- `mdK` 4D TMA store (`tm = .const 640`)
              intro _
              refine ⟨640, rfl, fun xs _ _ m hm hwf hlen => ?_⟩
              have hcta_tmaps : (L.cta c.val).tmaps = L.tmaps := by unfold Launch.cta; simp [hcluster, Dim3.size]
              rw [hcta_tmaps] at hm
              obtain ⟨mk, hmk, helem, hdims, _, _, s0, s1, s2, hstr, hs0, _, hs1, _, hs2, _⟩ := F₀.hmdK hBpos
              have hmeq : m = mk := Option.some.inj (hm.symm.trans hmk)
              subst hmeq
              have hboxlen : m.box.length = 4 := by
                unfold TensorMap.wellFormed at hwf
                simp only [Bool.and_eq_true, beq_iff_eq, hdims, List.length_cons, List.length_nil] at hwf
                exact hwf.1.1.1.1.1.1.2
              match hbox : m.box with
              | [b0, b1, b2, b3] =>
                rw [hdims] at hlen
                match xs with
                | [x0, x1, x2, x3] =>
                  refine ⟨by simp [helem, Width.bytes], fun idx _ a hpl => ?_⟩
                  obtain ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h, ha⟩ :=
                    TensorMap.place_fst_eq_4d hdims hstr hbox hpl
                  rw [helem] at ha ⊢; simp only [Width.bytes] at ha ⊢
                  have hbase16 := hBase16 640 m hmk
                  refine ⟨fun sz' s' i' hpre' => Or.inl ?_, ?_⟩
                  · have F' := extract_concrete_pre hL hT hSp hpre'
                    have hBpos' : 0 < sz'.B := by have := F'.hgz; omega
                    obtain ⟨m', hm', _, hdims', _, _, s0', s1', s2', hstr', hs0', _, hs1', _, hs2', _⟩ := F'.hmdK hBpos'
                    have hm_eq : m = m' := Option.some.inj (hmk.symm.trans hm')
                    subst hm_eq
                    have hHk_eq : sz'.Hk = sz₀.Hk := by
                      have := hdims'.symm.trans hdims
                      simp only [List.cons.injEq] at this; exact this.2.2.1
                    have hB_eq : sz'.B = sz₀.B := by
                      have := hdims'.symm.trans hdims
                      simp only [List.cons.injEq] at this; exact this.2.2.2.1
                    have hs_eq : s0' = s0 ∧ s1' = s1 ∧ s2' = s2 := by
                      have := hstr'.symm.trans hstr
                      simp only [List.cons.injEq] at this; exact ⟨this.1, this.2.1, this.2.2.1⟩
                    have ha' : (a : ℤ) = (m.base : ℤ) +
                        (((x0 + (idx % b0 : ℕ)).toNat : ℕ) : ℤ) * 2 +
                        (((x1 + (idx / b0 % b1 : ℕ)).toNat : ℕ) : ℤ) * (s0' : ℤ) +
                        (((x2 + (idx / b0 / b1 % b2 : ℕ)).toNat : ℕ) : ℤ) * (s1' : ℤ) +
                        (((x3 + (idx / b0 / b1 / b2 % b3 : ℕ)).toNat : ℕ) : ℤ) * (s2' : ℤ) := by
                      rw [ha, hs_eq.1, hs_eq.2.1, hs_eq.2.2]; push_cast; ring
                    rw [ha']
                    exact mdK_outputCell F' hm' hstr' hs0' hs1' hs2'
                      (by rw [hB_eq]; omega) (by omega) (by rw [hHk_eq]; omega) (by omega)
                  · have hm2 : m.base % 2 = 0 :=
                      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 2 ∣ 16) (Nat.dvd_of_mod_eq_zero hbase16))
                    have hs0_2 : s0 % 2 = 0 := by omega
                    have hs1_2 : s1 % 2 = 0 := by omega
                    have hs2_2 : s2 % 2 = 0 := by omega
                    rw [ha]; simp [Nat.add_mod, Nat.mul_mod, hm2, hs0_2, hs1_2, hs2_2]
                | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
              | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp [hbox] at hboxlen
            · exact load_valid_trivial
          · -- Loops: `[lp210, lp316]`
            intro vc hvc
            match hls : out.loops with
            | [lp0, lp1] =>
              rw [hls] at hloops_chk hvc
              simp only [checkLoops, Bool.and_eq_true] at hloops_chk
              obtain ⟨h210_chk, h316_chk⟩ := hloops_chk
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc
              rcases hvc with rfl | rfl
              · -- Loop 210: `invModified = []`, `subLoops = []`, 4 TMA loads
                cases vc with
                | mk site iv entryPc entryRegs invMods bodyRegs condTerm bodyExited bodyOps subLoops =>
                  cases invMods with
                  | cons _ _ => simp [checkLoop210] at h210_chk
                  | nil =>
                    cases subLoops with
                    | cons _ _ => simp [checkLoop210] at h210_chk
                    | nil =>
                      simp only [checkLoop210, List.all_eq_true] at h210_chk
                      unfold SymLoopVC.Valid; intro _
                      refine ⟨fun _ => True, trivial, fun _ _ _ h => by simp at h, fun _ _ =>
                        ⟨fun op hop => ?_, fun _ h => False.elim (List.not_mem_nil h),
                         fun _ _ => ⟨trivial, fun _ _ _ h => by simp at h⟩⟩⟩
                      obtain ⟨_, _, _, _, _, rfl⟩ := eq_of_matchLoad (h210_chk op hop)
                      exact load_valid_trivial
              · -- Loop 316: `mdQaccum` atomic reductions (`site 326`, `site 333`)
                unfold checkLoop316 at h316_chk
                split at h316_chk
                · rename_i site entryPc entryRegs k0 v0 k1 v1 bodyRegs condTerm bodyExited op0 op1
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h316_chk
                  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk0, hk1⟩, hv0⟩, hv1⟩, he0⟩, he1⟩, hb0⟩, hb1⟩, hcond⟩, hop0⟩, hop1⟩ := h316_chk
                  subst hk0; subst hk1
                  have hv0' := (symTermEq_iff v0 r588Inv).mp hv0; subst hv0'
                  have hv1' := (symTermEq_iff v1 r589Inv).mp hv1; subst hv1'
                  have he0' := (symTermEq_iff _ _).mp he0
                  have he1' := (symTermEq_iff _ _).mp he1
                  have hb0' := (symTermEq_iff _ _).mp hb0
                  have hb1' := (symTermEq_iff _ _).mp hb1
                  have hcond' := (symTermEq_iff _ _).mp hcond; subst hcond'
                  obtain ⟨s0', pc0', rfl⟩ := eq_of_matchDqa0 hop0
                  obtain ⟨s1', pc1', rfl⟩ := eq_of_matchDqa1 hop1
                  let nb : ℕ := (preSq L + 79) / 80
                  have hnb_pos : 0 < nb := by dsimp [nb]; have := F₀.hsq_pos; omega
                  have hnb_b : nb * 10240 < 2 ^ 31 := F₀.hnb_bound
                  have ht2_base : t2.eval (envFn c tid) = some (nb : ℤ) :=
                    eval_t2 F₀.hsq_pos F₀.hsq_lt rfl
                  have ht2_upd : ∀ k : ℕ, t2.eval (updEnv (envFn c tid) (.iter 1) (some (k : ℤ))) = some (nb : ℤ) :=
                    fun k => eval_t2 F₀.hsq_pos F₀.hsq_lt (by simp [updEnv, envFn])
                  unfold SymLoopVC.Valid; intro _
                  refine ⟨fun k => k < nb, hnb_pos, ?_, fun k hk => ?_⟩
                  · -- Entry (`k = 0`) matches `entryRegs` for `(B32, 588)` and `(B32, 589)`
                    intro τ i tInv hlk z hz
                    simp only [List.lookup, BEq.beq] at hlk
                    by_cases h588 : (decide (tyCode τ = tyCode B32) && decide (i = 588)) = true
                    · rw [h588] at hlk; simp only [Option.some.injEq] at hlk; subst hlk
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at h588
                      have hτ := SymRegs.tyCode_inj h588.1; have hi := h588.2; subst hτ; subst hi
                      rw [he0']
                      have hr0 : r588Inv.eval (updEnv (envFn c tid) (.iter 1) (some 0)) = some 0 := by
                        unfold r588Inv
                        rw [eval_app2 (show (SymTerm.var (.iter 1)).eval _ = some 0 by simp [SymTerm.eval, updEnv]) rfl]
                        simp [Fn2.eval, IBin.eval, ITy.read, Width.bits, toSigned]
                      rw [hr0] at hz; injection hz with hz; subst hz; rfl
                    · simp only [Bool.not_eq_true] at h588; rw [h588] at hlk
                      by_cases h589 : (decide (tyCode τ = tyCode B32) && decide (i = 589)) = true
                      · rw [h589] at hlk; simp only [Option.some.injEq] at hlk; subst hlk
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at h589
                        have hτ := SymRegs.tyCode_inj h589.1; have hi := h589.2; subst hτ; subst hi
                        rw [he1']
                        have hinv0 : r589Inv.eval (updEnv (envFn c tid) (.iter 1) (some 0)) =
                            some ((2 ^ 32 - (nb : ℤ)) % 2 ^ 32) := by
                          unfold r589Inv
                          have ht2_0 : t2.eval (updEnv (envFn c tid) (.iter 1) (some 0)) = some (nb : ℤ) := by
                            simpa using ht2_upd 0
                          rw [eval_app2 (show (SymTerm.var (.iter 1)).eval _ = some 0 by simp [SymTerm.eval, updEnv]) ht2_0]
                          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                          rw [toSigned_eq_self (w := .w32) (z := 0) (by decide) (by decide),
                              toSigned_eq_self (w := .w32) (z := (nb : ℤ)) (by omega) (by simp [Width.bits]; omega)]
                          omega
                        have hent0 : r589Entry.eval (envFn c tid) = some ((2 ^ 32 - (nb : ℤ)) % 2 ^ 32) := by
                          unfold r589Entry
                          rw [eval_app1 ht2_base]
                          simp only [Fn1.evalIn, Fn1.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                          rw [show (2 ^ 32 - (nb : ℤ)) = -(nb : ℤ) + 2 ^ 32 by ring, Int.add_emod_right]
                        rw [hinv0] at hz; injection hz with hz; subst hz; exact hent0
                      · simp only [Bool.not_eq_true] at h589; rw [h589] at hlk; cases hlk
                  · -- Body (`k < nb`) + Back-edge (`k → k + 1`)
                    let envK := updEnv (envFn c tid) (.iter 1) (some (k : ℤ))
                    have ⟨ha0_ev, ha1_ev⟩ := eval_dqa_addrs (L := L) (env := envK) hcy_lt31 hcz_lt31 hk hnb_b
                      (by simp [envK, updEnv, envFn, cy]) (by simp [envK, updEnv, envFn, cz])
                      (by simp [envK, updEnv]) (by simp [envK, updEnv, envFn])
                      (by simp [envK, updEnv, envFn]) (by simp [envK, updEnv, envFn])
                    have hbuf_bounds : ∀ off : ℕ, off < 10240 →
                        let p : ℤ := paramInt L 976 .w64 + (((k * 10240 + off : ℕ) : ℤ) +
                          (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
                          (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4
                        0 ≤ p ∧ p + 4 ≤ 2 ^ 64 := by
                      intro off hoff p
                      have hflat_lt : k * 10240 + off < nb * 10240 := by
                        have : (k + 1) * 10240 ≤ nb * 10240 := Nat.mul_le_mul_right 10240 hk
                        omega
                      have hbc := mdQaccum_outputBufferCell (M₀ := M₀) F₀ hflat_lt (F₀.hgy ▸ hcy_lt) (F₀.hgz ▸ hcz_lt)
                      obtain ⟨layout, hlay, view, hview, hcell⟩ := hbc
                      have hob := F₀.hobuf layout hlay
                      obtain ⟨idxv, hidxv⟩ := List.mem_iff_getElem?.mp hview
                      have hpl := (hob idxv view hidxv).1 p .w32 hcell
                      exact ⟨hpl.1.1, hpl.1.2⟩
                    refine ⟨fun op hop => ?_, fun _ h => False.elim (List.not_mem_nil h), fun _ hcond_ne => ?_⟩
                    · -- `bodyOps = [op0, op1]`
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
                      rcases hop with rfl | rfl
                      · intro _
                        have ⟨hlo, hhi⟩ := hbuf_bounds 0 (by decide)
                        have hbase0_eq : paramInt L 976 .w64 + (((k * 10240 + 0 : ℕ) : ℤ) +
                            (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
                            (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4 =
                            paramInt L 976 .w64 + (((k * 10240 : ℕ) : ℤ) +
                            (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
                            (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4 := by simp
                        rw [hbase0_eq] at hlo hhi
                        rw [Int.emod_eq_of_lt hlo (by omega)] at ha0_ev
                        refine ⟨by decide, _, ha0_ev, fun j hj => ?_⟩
                        intro sz' s' i' hpre'
                        have F' := extract_concrete_pre hL hT hSp hpre'
                        have htoNat := Int.toNat_of_nonneg hlo
                        have hflat_lt : k * 10240 + j < ((preSq L + 79) / 80) * 10240 := by
                          have : (k + 1) * 10240 ≤ nb * 10240 := Nat.mul_le_mul_right 10240 hk
                          dsimp [nb] at this; omega
                        have haddr_j : (((paramInt L 976 .w64 + (((k * 10240 : ℕ) : ℤ) +
                            (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
                            (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4).toNat + j * Width.w32.bytes : ℕ) : ℤ) =
                            paramInt L 976 .w64 + (((k * 10240 + j : ℕ) : ℤ) +
                            (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
                            (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4 := by
                          simp only [Width.bytes]
                          rw [Int.natCast_add, htoNat]; push_cast; ring
                        rw [haddr_j]
                        exact Or.inr (mdQaccum_outputBufferCell F' hflat_lt (F'.hgy ▸ hcy_lt) (F'.hgz ▸ hcz_lt))
                      · intro _
                        have ⟨hlo, hhi⟩ := hbuf_bounds 5120 (by decide)
                        rw [Int.emod_eq_of_lt hlo (by omega)] at ha1_ev
                        refine ⟨by decide, _, ha1_ev, fun j hj => ?_⟩
                        intro sz' s' i' hpre'
                        have F' := extract_concrete_pre hL hT hSp hpre'
                        have htoNat := Int.toNat_of_nonneg hlo
                        have hflat_lt : k * 10240 + (5120 + j) < ((preSq L + 79) / 80) * 10240 := by
                          have : (k + 1) * 10240 ≤ nb * 10240 := Nat.mul_le_mul_right 10240 hk
                          dsimp [nb] at this; omega
                        have haddr_j : (((paramInt L 976 .w64 + (((k * 10240 + 5120 : ℕ) : ℤ) +
                            (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
                            (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4).toNat + j * Width.w32.bytes : ℕ) : ℤ) =
                            paramInt L 976 .w64 + (((k * 10240 + (5120 + j) : ℕ) : ℤ) +
                            (cy : ℤ) * signedBits .w64 (paramInt L 1000 .w64) +
                            (cz : ℤ) * signedBits .w64 (paramInt L 1008 .w64)) * 4 := by
                          simp only [Width.bytes]
                          rw [Int.natCast_add, htoNat]; push_cast; ring
                        rw [haddr_j]
                        exact Or.inr (mdQaccum_outputBufferCell F' hflat_lt (F'.hgy ▸ hcy_lt) (F'.hgz ▸ hcz_lt))
                    · -- Back-edge (`k → k + 1`): `cond316.eval envK ≠ some 0 → k + 1 < nb` & register preservation
                      have hr589_k : r589Inv.eval envK = some ((2 ^ 32 + (k : ℤ) - (nb : ℤ)) % 2 ^ 32) := by
                        unfold r589Inv
                        rw [eval_app2 (show (SymTerm.var (.iter 1)).eval envK = some (k : ℤ) by simp [envK, SymTerm.eval, updEnv])
                            (ht2_upd k)]
                        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                        rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
                            toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega)]
                        omega
                      have hr589_body_k : r589Body.eval envK = some ((2 ^ 32 + (k : ℤ) + 1 - (nb : ℤ)) % 2 ^ 32) := by
                        unfold r589Body
                        rw [eval_app2 hr589_k rfl]
                        simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                        have hts1 : toSigned .w32 ((2 ^ 32 + (k : ℤ) - (nb : ℤ)) % 2 ^ 32) ≡
                            2 ^ 32 + (k : ℤ) - (nb : ℤ) [ZMOD (2 ^ 32 : ℤ)] :=
                          (toSigned_emod .w32 _).trans (Int.mod_modEq _ _)
                        have hts2 : toSigned .w32 1 = 1 := by decide
                        rw [hts2]
                        change _ ≡ _ [ZMOD (2 ^ 32 : ℤ)]
                        calc _ ≡ (2 ^ 32 + (k : ℤ) - (nb : ℤ)) + 1 [ZMOD 2 ^ 32] := hts1.add_right 1
                          _ = 2 ^ 32 + (k : ℤ) + 1 - (nb : ℤ) := by ring
                      have hk1_lt : k + 1 < nb := by
                        by_contra hge
                        have heq : k + 1 = nb := by omega
                        have hzero : r589Body.eval envK = some 0 := by
                          rw [hr589_body_k]; congr 1; omega
                        have hc0 : cond316.eval envK = some 0 := by
                          unfold cond316
                          rw [eval_app2 hzero rfl]
                          simp [Fn2.eval, ITy.read, Cmp.eval]
                        exact hcond_ne hc0
                      refine ⟨hk1_lt, ?_⟩
                      intro τ i tInv hlk z hz
                      simp only [List.lookup, BEq.beq] at hlk
                      by_cases h588 : (decide (tyCode τ = tyCode B32) && decide (i = 588)) = true
                      · rw [h588] at hlk; simp only [Option.some.injEq] at hlk; subst hlk
                        simp only [Bool.and_eq_true, decide_eq_true_eq] at h588
                        have hτ := SymRegs.tyCode_inj h588.1; have hi := h588.2; subst hτ; subst hi
                        rw [hb0']
                        have hr588_k : r588Inv.eval envK = some ((k * 10240 : ℕ) : ℤ) := by
                          unfold r588Inv
                          rw [eval_app2 (show (SymTerm.var (.iter 1)).eval envK = some (k : ℤ) by simp [envK, SymTerm.eval, updEnv]) rfl]
                          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                          rw [toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
                              toSigned_eq_self (w := .w32) (by decide) (by decide)]
                          have : k * 10240 < 2 ^ 31 := by
                            have := Nat.mul_le_mul_right 10240 hk; omega
                          push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
                        have hk1_mul : (k + 1) * 10240 < 2 ^ 31 := by
                          have := Nat.mul_le_mul_right 10240 (Nat.le_of_lt hk1_lt); omega
                        have hr588_k1 : r588Inv.eval (updEnv (envFn c tid) (.iter 1) (some ((k + 1 : ℕ) : ℤ))) =
                            some (((k + 1) * 10240 : ℕ) : ℤ) := by
                          unfold r588Inv
                          rw [eval_app2 (show (SymTerm.var (.iter 1)).eval _ = some ((k + 1 : ℕ) : ℤ) by simp [SymTerm.eval, updEnv]) rfl]
                          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                          rw [toSigned_eq_self (w := .w32) (z := ((k + 1 : ℕ) : ℤ)) (by omega) (by simp [Width.bits]; omega),
                              toSigned_eq_self (w := .w32) (z := 10240) (by decide) (by decide)]
                          push_cast; rw [Int.emod_eq_of_lt (by omega) (by omega)]
                        have hbody_ev : r588Body.eval envK = some (((k + 1) * 10240 : ℕ) : ℤ) := by
                          unfold r588Body
                          rw [eval_app2 hr588_k rfl]
                          simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                          have : k * 10240 < 2 ^ 31 := by
                            have := Nat.mul_le_mul_right 10240 hk; omega
                          rw [toSigned_eq_self (w := .w32) (z := ((k * 10240 : ℕ) : ℤ)) (by omega) (by simp [Width.bits]; omega),
                              toSigned_eq_self (w := .w32) (z := 10240) (by decide) (by decide)]
                          have hsum : ((k * 10240 : ℕ) : ℤ) + 10240 = (((k + 1) * 10240 : ℕ) : ℤ) := by push_cast; ring
                          rw [hsum, Int.emod_eq_of_lt (by omega) (by omega)]
                        rw [hr588_k1] at hz; injection hz with hz; subst hz; exact hbody_ev
                      · simp only [Bool.not_eq_true] at h588; rw [h588] at hlk
                        by_cases h589 : (decide (tyCode τ = tyCode B32) && decide (i = 589)) = true
                        · rw [h589] at hlk; simp only [Option.some.injEq] at hlk; subst hlk
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at h589
                          have hτ := SymRegs.tyCode_inj h589.1; have hi := h589.2; subst hτ; subst hi
                          rw [hb1']
                          have hr589_k1 : r589Inv.eval (updEnv (envFn c tid) (.iter 1) (some ((k + 1 : ℕ) : ℤ))) =
                              some ((2 ^ 32 + (k : ℤ) + 1 - (nb : ℤ)) % 2 ^ 32) := by
                            unfold r589Inv
                            rw [eval_app2 (show (SymTerm.var (.iter 1)).eval _ = some ((k + 1 : ℕ) : ℤ) by simp [SymTerm.eval, updEnv])
                                (ht2_upd (k + 1))]
                            simp only [Fn2.eval, IBin.eval, ITy.read, Width.bits, Option.map_some, ↓reduceIte, Option.some.injEq]
                            rw [toSigned_eq_self (w := .w32) (z := ((k + 1 : ℕ) : ℤ)) (by omega) (by simp [Width.bits]; omega),
                                toSigned_eq_self (w := .w32) (z := (nb : ℤ)) (by omega) (by simp [Width.bits]; omega)]
                            push_cast; omega
                          rw [hr589_k1] at hz; injection hz with hz; subst hz; exact hr589_body_k
                        · simp only [Bool.not_eq_true] at h589; rw [h589] at hlk; cases hlk
                · simp at h316_chk
            | [] | [_] | _ :: _ :: _ :: _ => rw [hls] at hloops_chk; simp [checkLoops] at hloops_chk
        · -- Prefix `shfl.sync.idx` warp-uniformity: `ts = [.unknown, tidX >> 5, tidX >> 5]`
          intro c i j hwarp t ht
          have hshfl_eq : shflT1.eval (envFn c i) = shflT1.eval (envFn c j) := by
            have hi_ev : shflT1.eval (envFn c i) = some ((i.val / 32 : ℕ) : ℤ) := by
              unfold shflT1
              rw [eval_app2 (show (SymTerm.var (.sreg .tidX)).eval (envFn c i) = some (i.val : ℤ) from rfl) rfl]
              simp only [Fn2.eval, ITy.read, Width.bits, show (Basic.u = Basic.s) = False from by decide,
                ↓reduceIte, show min (5 : ℤ).toNat 32 = 5 from rfl, Option.some.injEq]
              have h1 : (i.val : ℤ) / 2 ^ 5 = ((i.val / 32 : ℕ) : ℤ) := by omega
              rw [h1, Int.emod_eq_of_lt (by omega) (by have := i.isLt; omega)]
            have hj_ev : shflT1.eval (envFn c j) = some ((j.val / 32 : ℕ) : ℤ) := by
              unfold shflT1
              rw [eval_app2 (show (SymTerm.var (.sreg .tidX)).eval (envFn c j) = some (j.val : ℤ) from rfl) rfl]
              simp only [Fn2.eval, ITy.read, Width.bits, show (Basic.u = Basic.s) = False from by decide,
                ↓reduceIte, show min (5 : ℤ).toNat 32 = 5 from rfl, Option.some.injEq]
              have h1 : (j.val : ℤ) / 2 ^ 5 = ((j.val / 32 : ℕ) : ℤ) := by omega
              rw [h1, Int.emod_eq_of_lt (by omega) (by have := j.isLt; omega)]
            rw [hi_ev, hj_ev, hwarp]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl
          · rfl
          · exact hshfl_eq
          · exact hshfl_eq
        · -- Witness address `2^64 + 16` outside all 64-bit output / output-buffer cells
          have hle_264 : ∀ b w, OutputOrBufCellOf L M₀ b w → (b : Nat) + w.bytes ≤ 2 ^ 64 := by
            intro b w haw
            rcases haw sz₀ s₀ i₀ hpre₀ with hoc | hobc
            · obtain ⟨layout, hlay, view, hview, fl, hfl, e, target, hev, htw⟩ := hoc
              have hvm := (hall sz₀ s₀ i₀ hpre₀).1 layout hlay
              have hlt := hvm.2 view hview fl hfl e (b : ℤ) target w hev htw
              exact_mod_cast hlt.2
            · obtain ⟨layout, hlay, view, hview, hbc⟩ := hobc
              have hob := (hall sz₀ s₀ i₀ hpre₀).2.2.2.2.2.2 layout hlay
              obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hview
              have hlt := (hob k view hk).1 (b : ℤ) w hbc
              exact_mod_cast hlt.1.2
          refine ⟨2 ^ 64 + 16, ?_, ?_⟩
          · intro b w haw
            exact Or.inl (Nat.le_trans (hle_264 b w haw) (by decide))
          · intro b w d haw _ _ _
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (hle_264 b w haw) (by decide))

end ConcreteProof

#print axioms sgrid_frame_and_footprint

end FA_4.kernel_cutlass_kernel_flash_attncuteflash_bwd_sm.c5dd280e2d.Concrete
