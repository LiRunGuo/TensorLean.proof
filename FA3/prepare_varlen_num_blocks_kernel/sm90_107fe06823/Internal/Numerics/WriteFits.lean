import Reconstruct.Numerics.InfReplay
import FA3.prepare_varlen_num_blocks_kernel.sm90_107fe06823.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `prepare_varlen_num_blocks_kernel` (sm90, `107fe06823`).

All floating-point error propagation & tolerance inequalities are verified strictly inside
Lean's kernel via ONE balanced `CheckTree` (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Numerics

namespace FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Numerics

private def bm_0 : IntBndMap := summaryBnds summary []
private def bm_1 : IntBndMap := bm_0.set Var.tid 0 ((summary.ntid : ℤ) - 1)
private def fs_0 : List AffForm := []

set_option maxRecDepth 200000 in
private def checks : CheckTree :=
  
  CheckTree.leaf (WriteDyEst.Fits WriteDyEst.exact (none))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem checks_ok : checks.allTrue = true := by decide

private theorem write_0_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    : WriteDyEst.exact.Holds unspecified env M0 w_0.ptxValue :=
  rule_writeExact rfl

private theorem write_1_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    : WriteDyEst.exact.Holds unspecified env M0 w_1.ptxValue :=
  rule_writeExact rfl

private theorem write_2_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    : WriteDyEst.exact.Holds unspecified env M0 w_2.ptxValue :=
  rule_writeExact rfl

private theorem write_3_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    : WriteDyEst.exact.Holds unspecified env M0 w_3.ptxValue :=
  rule_writeExact rfl

private theorem write_4_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    : WriteDyEst.exact.Holds unspecified env M0 w_4.ptxValue :=
  rule_writeExact rfl

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨WriteDyEst.exact, List.Mem.head _, write_0_holds⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨WriteDyEst.exact, List.Mem.head _, write_1_holds⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨WriteDyEst.exact, List.Mem.head _, write_2_holds⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨WriteDyEst.exact, List.Mem.head _, write_3_holds⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads _ => ⟨WriteDyEst.exact, List.Mem.head _, write_4_holds⟩⟩

#print axioms write_fits

end FA_3.prepare_varlen_num_blocks_kernel.«107fe06823».Numerics
