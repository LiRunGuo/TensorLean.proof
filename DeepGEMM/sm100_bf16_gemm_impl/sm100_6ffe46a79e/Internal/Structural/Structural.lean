import DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Internal.Structural.Summary
import Reconstruct.SummaryTactic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero SMT/cvc5, zero `native_decide`,
zero `sorryAx`) full structural correctness proof for DeepGEMM's SM100 BF16 M-grouped contiguous GEMM
(`sm100_bf16_gemm_impl`, `sm100_6ffe46a79e`, `GemmType::MGroupedContiguous`, `BLOCK_M = 256`,
`BLOCK_N = 128`, `BLOCK_K = 64`, `SHAPE_N = 4096`, `SHAPE_K = 4096`, `kNumGroups = 4`, `kNumSMs = 148`,
`kSwapAB = true`, `kWithAccumulation = false`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
set_option maxRecDepth 200000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.common.types
open CUDA.deepgemm.src.deep_gemm.include.deep_gemm.impls.sm100_bf16_gemm
open _ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj256ELj128ELj64ELj4ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb1ELb0ELNS_8GemmTypeE1ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC_

namespace DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Structural

/-! ## 1. Shared Term Abbreviations -/

private abbrev t0 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 255)) (.const 8)
private abbrev t1 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) t0 (.const 5)
private abbrev t2 : SymTerm := .app1 .pnot (.app2 (.setp .ge ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) t1)
private abbrev t3 : SymTerm := .app3 (.madLo ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) (.var (.iter 0)) (.const 1)) (.const 1)) (.const 1)) (.const 148) (.var (.sreg .ctaidX))
private abbrev t4 : SymTerm := .app3 .selp (.app2 (.setp .eq ⟨.b, .w64⟩) (.var (.iter 0)) (.const 0)) (.var (.sreg .ctaidX)) t3
private abbrev t5 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) t4
private abbrev t6 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t4 (.const 5)) (.const 134217720)
private abbrev t7 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 t6) (.const 8))
private abbrev t8 : SymTerm := .app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) t5 (.const 255)) t7
private abbrev t9 : SymTerm := .app2 (.mulWide ⟨.u, .w16⟩) t8 (.const 128)
private abbrev t10 : SymTerm := .app2 (.ibin .rem ⟨.u, .w32⟩) (.var .boxElem) (.const 64)
private abbrev t11 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) t9 t10
private abbrev t12 : SymTerm := .app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t11 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t11 (.var (.tmapDim 320 0)))
private abbrev t13 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) (.app1 (.cvt false .w16 false .w32 .w32) (.app2 (.ibin .sub ⟨.s, .w16⟩) t5 (.app2 (.ibin .mulLo ⟨.s, .w16⟩) t8 t7))) (.const 255)
private abbrev t14 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t6 t13) (.const 8)
private abbrev t15 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 2)) (.const 4)
private abbrev t16 : SymTerm := .app2 (.ibin .div ⟨.u, .w32⟩) (.var .boxElem) (.const 64)
private abbrev t17 : SymTerm := .app2 (.ibin .rem ⟨.u, .w32⟩) t16 (.const 16)
private abbrev t18 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t14 t15) t17
private abbrev t19 : SymTerm := .app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t18 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t18 (.var (.tmapDim 320 1)))
private abbrev t20 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t11
private abbrev t21 : SymTerm := .app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 320)) (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t20 (.const 2))
private abbrev t22 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t18
private abbrev t23 : SymTerm := .app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 2)) (.const 2)
private abbrev t24 : SymTerm := .app2 (.ibin .mulLo ⟨.u, .w64⟩) t22 t23
private abbrev t25 : SymTerm := .app1 (.cvt false .w32 false .w64 .w64) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .mulHi ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) (.const 2)) (.const 464320789)) (.const 2))
private abbrev t26 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) t25 (.const 1)
private abbrev t27 : SymTerm := .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.setp .le ⟨.s, .w64⟩) (.const 0) t25) (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t25 (.const 1)) (.const 0))) (.app2 (.setp .le ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t25) (.const 4294967295))
private abbrev t38 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .or ⟨.b, .w32⟩) t9 (.const 64)) t10
private abbrev t39 : SymTerm := .app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t38 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t38 (.var (.tmapDim 320 0)))
private abbrev t40 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t38
private abbrev t41 : SymTerm := .app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 320)) (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t40 (.const 2))
private abbrev t45 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t15 t14) (.const 16)) t17
private abbrev t46 : SymTerm := .app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t45 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t45 (.var (.tmapDim 320 1)))
private abbrev t47 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t45
private abbrev t48 : SymTerm := .app2 (.ibin .mulLo ⟨.u, .w64⟩) t47 t23
private abbrev t53 : SymTerm := .app2 (.shr ⟨.u, .w32⟩) (.var .tid) (.const 5)
private abbrev t54 : SymTerm := .app2 (.pbin .and) t2 (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) t53 (.const 2))) (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) t53 (.const 1)))) (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) t53 (.const 0)))) (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) (.app3 .selp (.app2 (.setp .eq ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.b, .w32⟩) (.var .tid) (.const 31)) (.const 0)) (.const 1) (.const 0)) (.const 0))))
private abbrev t55 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 0 .w64)) (.app2 (.mulWide ⟨.u, .w32⟩) t14 (.const 4))
private abbrev t56 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) (.var (.sreg .ctaidX))
private abbrev t57 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) (.var (.sreg .ctaidX)) (.const 5)) (.const 134217720)
private abbrev t58 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 t57) (.const 8))
private abbrev t59 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) t3
private abbrev t60 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) t3 (.const 5)) (.const 134217720)
private abbrev t61 : SymTerm := .app1 (.cvt false .w32 false .w16 .w16) (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 t60) (.const 8))
private abbrev t62 : SymTerm := .app3 .selp (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.iter 0)) (.const 0)) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and ⟨.b, .w32⟩) (.app1 (.cvt false .w16 false .w32 .w32) (.app2 (.ibin .sub ⟨.s, .w16⟩) t56 (.app2 (.ibin .mulLo ⟨.s, .w16⟩) (.app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) t56 (.const 255)) t58) t58))) (.const 255))) (.const 256)) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) t57) (.const 256))) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.app2 (.ibin .and ⟨.b, .w32⟩) (.app1 (.cvt false .w16 false .w32 .w32) (.app2 (.ibin .sub ⟨.s, .w16⟩) t59 (.app2 (.ibin .mulLo ⟨.s, .w16⟩) (.app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) t59 (.const 255)) t61) t61))) (.const 255))) (.const 256)) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) t60) (.const 256)))
private abbrev t63 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 8)) (.const 6)
private abbrev t66 : SymTerm := .app2 (.ibin .rem ⟨.u, .w32⟩) t16 (.const 256)
private abbrev t67 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) t14 t66
private abbrev t68 : SymTerm := .app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t67 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t67 (.var (.tmapDim 64 1)))
private abbrev t70 : SymTerm := .app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t67) (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) (.const 2))
private abbrev t71 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t66) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t13) (.const 256))) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t6) (.const 256))
private abbrev t72 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) t10
private abbrev t73 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 1))) (.const 512)
private abbrev t75 : SymTerm := .app1 (.initCell .w32) t55
private abbrev t76 : SymTerm := .app2 (.setp .gt ⟨.s, .w32⟩) t75 (.const 0)
private abbrev t77 : SymTerm := .app2 (.ibin .rem ⟨.u, .w32⟩) t16 (.const 128)
private abbrev t78 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp t76 (.app2 (.shl ⟨.b, .w32⟩) t75 (.const 12)) (.const 0)) t9) t77
private abbrev t79 : SymTerm := .app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w32⟩) t78 (.const 0)) (.app2 (.setp .lt ⟨.u, .w32⟩) t78 (.var (.tmapDim 192 1)))
private abbrev t80 : SymTerm := .app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t78) (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 2)) (.const 2))
private abbrev t81 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) t77) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app3 .selp t76 (.app1 (.cvt true .w32 false .w64 .w64) t75) (.const 0)) (.const 4096))) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) (.app1 (.cvt false .w16 false .w32 .w32) t8)) (.const 128))
private abbrev t82 : SymTerm := .app2 (.ibin .div ⟨.s, .w64⟩) t81 (.const 4096)
private abbrev t83 : SymTerm := .app2 (.ibin .rem ⟨.s, .w64⟩) t81 (.const 4096)

private def writeLoop : Option LoopSummary :=
  some { depth := 1, trips := .const 8, tripsHold := .const 1, site := 583, entry := .const 1, outers := [(548, t26, t27)] }

private def readLoop : Option LoopSummary :=
  some { depth := 1, trips := .const 8, tripsHold := .const 1, site := 118, entry := .const 1, outers := [(99, t26, t27)] }

private def kTerm32 : Nat → SymTerm
  | 0 => .app2 (.ibin .add ⟨.s, .w32⟩) t63 t10
  | s + 1 => .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t63 (.const ((s + 1) * 64 : ℕ))) t10

private def kTermIdx : Nat → SymTerm
  | 0 => .app2 (.ibin .add ⟨.s, .w64⟩) t72 t73
  | s + 1 => .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const ((s + 1) * 64 : ℕ)) t72) t73

private theorem summary_ntid : summary.ntid = 256 := rfl
private theorem summary_params : summary.params = [(8, .w32), (0, .w64)] := rfl

/-! ## 2. Arithmetic & `evalInt` Helpers -/

private theorem nat_and_255 (x : Nat) : x &&& 255 = x % 256 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 8
  simpa using this

private theorem nat_and_134217720 (x : Nat) (hx : x < 2 ^ 27) :
    x &&& 134217720 = (x / 8) * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hR : ((x / 8) * 8).testBit i = if i < 3 then false else x.testBit i := by
    have h1 : (x / 8) * 8 = 2 ^ 3 * (x / 8) + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs with hlt
    · simp
    · simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add, show 3 + (i - 3) = i by omega]
  rw [hR]
  by_cases hi3 : i < 3
  · have hm : (134217720 : Nat).testBit i = false := by
      interval_cases i <;> decide
    simp [hi3, hm]
  · by_cases hi27 : i < 27
    · have hm : (134217720 : Nat).testBit i = true := by
        have hsum : (134217720 : Nat) = 2 ^ 3 * (2 ^ 24 - 1) + 0 := by decide
        rw [hsum, Nat.testBit_two_pow_mul_add _ (by decide)]
        have : ¬ (i < 3) := hi3
        simp only [this, ↓reduceIte]
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hi3, hm]
    · have hxb : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 27 ≤ i)))
      simp [hi3, hxb]

private theorem nat_or_64_of_mul128 (n : Nat) : (n * 128) ||| 64 = n * 128 + 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hL : (n * 128).testBit i = if i < 7 then false else n.testBit (i - 7) := by
    have h1 : n * 128 = 2 ^ 7 * n + 0 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide)]
    split_ifs <;> simp
  have hR : (n * 128 + 64).testBit i = if i < 7 then (64 : Nat).testBit i else n.testBit (i - 7) := by
    have h1 : n * 128 + 64 = 2 ^ 7 * n + 64 := by omega
    rw [h1, Nat.testBit_two_pow_mul_add _ (by decide : 64 < 2 ^ 7)]
  rw [hL, hR]
  by_cases hi7 : i < 7
  · simp [hi7]
  · have h64 : (64 : Nat).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 64 < 2 ^ 7)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)))
    simp [hi7, h64]

private theorem nat_magic_div148 (x : Nat) (hx : x < 2 ^ 28) :
    (((x / 4) * 464320789) / 4294967296) / 4 = x / 148 := by
  omega

private theorem bumpLast_zero_local : ∀ (xs : List ℤ), bumpLast xs 0 = xs
  | [] => rfl
  | [x] => by simp [bumpLast]
  | x :: y :: rest => by simp [bumpLast, bumpLast_zero_local (y :: rest)]

private theorem int_nat_add_mod64 {a b : Nat} (h : a + b < 2 ^ 64) :
    ((a : ℤ) + (b : ℤ)) % 2 ^ 64 = ((a + b : ℕ) : ℤ) := by
  have : ((a : ℤ) + (b : ℤ)) = ((a + b : ℕ) : ℤ) := by push_cast; rfl
  rw [this, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast h)]

section EvalHelpers
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

private theorem evalInt_eq_one_of_holdsIn {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {p : SymTerm}
    (h : HoldsIn env M₀ p) : evalInt env M₀ p = some 1 := by
  dsimp only [HoldsIn] at h; simp [evalInt, h]

private theorem holdsIn_pbin_and {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm}
    (h : HoldsIn env M₀ (.app2 (.pbin .and) a b)) :
    HoldsIn env M₀ a ∧ HoldsIn env M₀ b := by
  dsimp only [HoldsIn, SymTerm.evalVal] at h ⊢
  cases ha : SymTerm.evalVal env M₀ a with
  | none => simp [ha] at h
  | some va =>
    cases hb : SymTerm.evalVal env M₀ b with
    | none => simp [ha, hb] at h
    | some vb =>
      simp only [ha, hb, Option.bind_eq_bind, Option.bind_some] at h
      cases va with
      | int xa =>
        cases vb with
        | int xb =>
          rw [fn2_evalVal_pbin] at h
          simp only [Fn2.eval, Option.map_some, Option.some.injEq, Val.int.injEq] at h
          by_cases h1 : (xa == 1) && (xb == 1)
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact ⟨by rw [h1.1], by rw [h1.2]⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; omega
        | num f v =>
          have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int xa) (.num f v) = some (.int 0) := by
            dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
              Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
            simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
              ↓reduceIte, show (Val.num f v == Val.int 1) = false from rfl, Bool.and_false, Bool.false_eq_true]
          rw [h0] at h; cases h
        | pair lo hi =>
          have h0 : Fn2.evalVal env M₀ (.pbin .and) (.int xa) (.pair lo hi) = some (.int 0) := by
            dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
              Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
            simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
              ↓reduceIte, show (Val.pair lo hi == Val.int 1) = false from rfl, Bool.and_false, Bool.false_eq_true]
          rw [h0] at h; cases h
      | num f v =>
        have h0 : Fn2.evalVal env M₀ (.pbin .and) (.num f v) vb = some (.int 0) := by
          dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
            Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
          simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
            ↓reduceIte, show (Val.num f v == Val.int 1) = false from rfl, Bool.false_and, Bool.false_eq_true]
        rw [h0] at h; cases h
      | pair lo hi =>
        have h0 : Fn2.evalVal env M₀ (.pbin .and) (.pair lo hi) vb = some (.int 0) := by
          dsimp only [Fn2.evalVal, Fn2.instr, Scratch.run, exec, Thread.eval, Scratch.thread,
            Scratch.regs, Scratch.r, RegFile.get, Thread.set, RegFile.set, Thread.next, upd]
          simp only [Nat.reduceSub, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.getD_some, show (1 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 0 from by decide,
            ↓reduceIte, show (Val.pair lo hi == Val.int 1) = false from rfl, Bool.false_and, Bool.false_eq_true]
        rw [h0] at h; cases h

private theorem evalInt_not_b32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 2 ^ 32) :
    evalInt env M₀ (.app1 (.iun .not ⟨.b, .w32⟩) a) = some ((2 ^ 32 - 1 - va : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_iun, Fn1.eval, Option.map_some, Width.bits, Option.some.injEq]
  omega

private theorem evalInt_mulHi_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .mulHi ⟨.u, .w32⟩) a b) = some (((va * vb) / 2 ^ 32 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hlt : (va * vb) / 2 ^ 32 < 2 ^ 32 := by
    have : va * vb < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul_of_lt_of_lt hva hvb
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32)).mpr this
  have h1 : (va : ℤ) * (vb : ℤ) / 2 ^ 32 = (((va * vb) / 2 ^ 32 : ℕ) : ℤ) := by
    rw [← Int.natCast_mul]
    change ((va * vb : ℕ) : ℤ) / ((2 ^ 32 : ℕ) : ℤ) = _
    rw [← Int.natCast_ediv]
  rw [h1]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_mulWide_u16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.mulWide ⟨.u, .w16⟩) a b) = some ((va * vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_mulWide, Fn2.eval, Option.map_some, ITy.read, Width.dbl, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; ring]
  have hlt : va * vb < 2 ^ 32 := by nlinarith
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_mulWide_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) a b) = some ((va * vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_mulWide, Fn2.eval, Option.map_some, ITy.read, Width.dbl, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; ring]
  have hlt : va * vb < 2 ^ 64 := by nlinarith
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_min_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 2 ^ 32) (hvb : vb < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .min ⟨.u, .w32⟩) a b) = some ((min va vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hmin : min (va : ℤ) (vb : ℤ) = ((min va vb : ℕ) : ℤ) := by omega
  rw [hmin, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]

private theorem evalInt_cvt_u32_u16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w16 .w16) a) = some ((va % 65536 : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Option.map_some, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.some.injEq]
  omega

private theorem evalInt_cvt_u16_u32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 65536) :
    evalInt env M₀ (.app1 (.cvt false .w16 false .w32 .w32) a) = some (va : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Option.map_some, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.some.injEq]
  omega

private theorem evalInt_cvt_u32_u64_nat {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 2 ^ 32) :
    evalInt env M₀ (.app1 (.cvt false .w32 false .w64 .w64) a) = some (va : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some,
    fn1_evalVal_cvt, Fn1.eval, Option.map_some, Width.bits, Bool.false_eq_true, false_and, ↓reduceIte,
    Option.some.injEq]
  omega

private theorem evalInt_cvt_s32_s64_nat {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 2 ^ 31) :
    evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) a) = some (va : ℤ) :=
  evalInt_cvt_s32_s64_of_lt ha (Int.natCast_nonneg va) (by exact_mod_cast hva)

private theorem evalInt_and_b16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) a b) = some ((va &&& vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, bitsOf, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hva' : (va : ℤ) < 2 ^ 16 := by omega
  have hvb' : (vb : ℤ) < 2 ^ 16 := by omega
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hva',
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hvb',
    Int.toNat_natCast, Int.toNat_natCast]
  have hlt : va &&& vb < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_left (by omega)
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_or32_b {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {va m : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hva : va < 2 ^ 32) (hm : m < 2 ^ 32) :
    evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) a (.const (m : ℤ))) = some ((va ||| m : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt (evalInt_const env M₀ (m : ℤ)),
    Option.bind_some, fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, bitsOf, Width.bits,
    reduceCtorEq, ↓reduceIte, Option.some.injEq]
  have hva' : (va : ℤ) < 2 ^ 32 := by omega
  have hm' : (m : ℤ) < 2 ^ 32 := by omega
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hva',
    Int.emod_eq_of_lt (Int.natCast_nonneg _) hm',
    Int.toNat_natCast, Int.toNat_natCast]
  have hlt : va ||| m < 2 ^ 32 := Nat.or_lt_two_pow hva hm
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)

private theorem evalInt_div_u16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb0 : 0 < vb) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w16⟩) a b) = some ((va / vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits,
    reduceCtorEq, false_and, or_false, show (vb : ℤ) ≠ 0 by omega, ↓reduceIte, Option.some.injEq]
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by have := Nat.div_le_self va vb; omega)

private theorem evalInt_mulLo_s16 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 32768) (hvb : vb < 32768) (hprod : va * vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w16⟩) a b) = some ((va * vb : ℕ) : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
    Option.some.injEq]
  rw [toSigned_eq_self (w := .w16) (by omega) (by simp [Width.bits]; omega),
    toSigned_eq_self (w := .w16) (by omega) (by simp [Width.bits]; omega)]
  rw [show (va : ℤ) * (vb : ℤ) = ((va * vb : ℕ) : ℤ) by push_cast; ring]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)

private theorem evalInt_sub_s16_wrap {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℕ}
    (ha : evalInt env M₀ a = some (va : ℤ)) (hb : evalInt env M₀ b = some (vb : ℤ))
    (hva : va < 65536) (hvb : vb < 65536) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) a b) = some (((va : ℤ) - (vb : ℤ)) % 65536) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits, ↓reduceIte,
    Option.some.injEq]
  have h1 : toSigned .w16 (va : ℤ) ≡ (va : ℤ) [ZMOD 65536] := by
    simp only [toSigned, Width.bits, Int.ModEq]; split_ifs <;> omega
  have h2 : toSigned .w16 (vb : ℤ) ≡ (vb : ℤ) [ZMOD 65536] := by
    simp only [toSigned, Width.bits, Int.ModEq]; split_ifs <;> omega
  exact h1.sub h2

private theorem evalInt_sub64_b {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.ibin .sub ⟨.b, .w64⟩) a b) = some ((va - vb) % 2 ^ 64) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_ibin, Fn2.eval, Option.map_some, IBin.eval, ITy.read, Width.bits, reduceCtorEq,
    ↓reduceIte, Option.some.injEq]

private theorem evalInt_initCell_w32 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {a : SymTerm} {addr v : ℕ}
    (ha : evalInt env M₀ a = some (addr : ℤ))
    (hload : M₀.load addr .w32 = some (.int (v : ℤ))) :
    evalInt env M₀ (.app1 (.initCell .w32) a) = some (v : ℤ) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, Option.bind_some, Fn1.evalVal,
    Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, hload]

private theorem evalInt_setp_b {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {c : Cmp} {w : Width}
    {a b : SymTerm} {va vb : ℤ}
    (ha : evalInt env M₀ a = some va) (hb : evalInt env M₀ b = some vb) :
    evalInt env M₀ (.app2 (.setp c ⟨.b, w⟩) a b) =
      some (if c.eval va vb then 1 else 0) := by
  rw [evalInt, SymTerm.evalVal]
  simp only [Option.bind_eq_bind, evalVal_of_evalInt ha, evalVal_of_evalInt hb, Option.bind_some,
    fn2_evalVal_setp, Fn2.eval, ITy.read, Option.map_some, reduceCtorEq, ↓reduceIte]

private theorem eval_and_ne_real {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {r : ExtReal 𝕜}
    (h : eval binding params L M₀ (.and a b) = some (.real r)) : False := by
  simp only [eval, Option.bind_eq_bind] at h
  cases ha : eval binding params L M₀ a with
  | none => simp [ha] at h
  | some va =>
    rw [ha, Option.bind_some] at h
    cases hta : va.toInt with
    | none => simp [hta] at h
    | some za =>
      rw [hta, Option.bind_some] at h
      split_ifs at h with hz
      · cases h
      · cases hb : eval binding params L M₀ b with
        | none => simp [hb] at h
        | some vb =>
          rw [hb, Option.bind_some] at h
          cases htb : vb.toInt with
          | none => simp [htb] at h
          | some zb => rw [htb, Option.bind_some] at h; cases h

private theorem eval_and_of_toInt {L : Launch 𝕜} {M₀ : Mem 𝕜} {a b : Layout.Expr} {v : ℤ}
    (h : (eval binding params L M₀ (a.and b)).bind SrcValue.toInt = some v) (hv : v ≠ 0) :
    (∃ va, (eval binding params L M₀ a).bind SrcValue.toInt = some va ∧ va ≠ 0) ∧
    (∃ vb, (eval binding params L M₀ b).bind SrcValue.toInt = some vb ∧ vb ≠ 0) := by
  simp only [eval, Option.bind_eq_bind] at h
  cases hea : eval binding params L M₀ a with
  | none => simp [hea] at h
  | some sva =>
    rw [hea, Option.bind_some] at h
    cases hta : sva.toInt with
    | none => simp [hta] at h
    | some va =>
      rw [hta, Option.bind_some] at h
      split_ifs at h with h0
      · simp only [Option.pure_def, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
        exact absurd h.symm hv
      · cases heb : eval binding params L M₀ b with
        | none => simp [heb] at h
        | some svb =>
          rw [heb, Option.bind_some] at h
          cases htb : svb.toInt with
          | none => simp [htb] at h
          | some vb =>
            rw [htb, Option.bind_some] at h
            simp only [Option.pure_def, Option.bind_some, SrcValue.toInt, Option.some.injEq] at h
            split_ifs at h with h1
            · exact ⟨⟨va, by simp [hea, hta], h0⟩, ⟨vb, by simp [heb, htb], h1⟩⟩
            · exact absurd h.symm hv

/-! ## 3. Launch-Fits & Precondition Extraction (`PreFacts`) -/

private def glBaseOf (L : Launch 𝕜) : Nat := (paramInt L 0 .w64).toNat

private structure PreFacts (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  ht : sz.t = .mGroupedContiguous
  hacc : sz.accumulate = false
  hN : sz.N = 4096
  hK : sz.K = 4096
  hG : sz.G = 4
  hM_lt : sz.M < 2 ^ 31
  hload8 : L.param.load 8 .w32 = some (.int (sz.M : ℤ))
  hgl_lt : glBaseOf L < 2 ^ 64
  hload0 : L.param.load 0 .w64 = some (.int (glBaseOf L : ℤ))
  hint0 : MemRead.intAt? L.param 0 .w64 = some (glBaseOf L : ℤ)
  hgx : L.nctaid.x = 148
  hgy : L.nctaid.y = 1
  hgz : L.nctaid.z = 1
  hmaps_of_pos : 0 < sz.M →
    (∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, sz.M] ∧
      ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
      ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40) ∧
    (∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [4096, 16384] ∧
      mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
      ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40) ∧
    (∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w16 ∧ md.dims = [4096, sz.M] ∧
      md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
      ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40) ∧
    (∀ m : Nat, m < sz.M →
      glBaseOf L + m * 4 + 4 ≤ 2 ^ 64 ∧
      ∃ v : Nat, v < 2 ^ 32 ∧ M₀.load (glBaseOf L + m * 4) .w32 = some (.int (v : ℤ)) ∧
        (toSigned .w32 (v : ℤ) = -1 ∨ (0 ≤ toSigned .w32 (v : ℤ) ∧ toSigned .w32 (v : ℤ) < 4)))

private theorem extract_preFacts {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L)
    (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀) :
    PreFacts L M₀ sz := by
  have hload8_all := hL.intParam_facts (off := 8) (w := .w32) (by rw [summary_params]; decide) (by decide)
  obtain ⟨hload8, hint8, hp8_lo, hp8_hi⟩ := hload8_all
  have hload0_all := hL.intParam_facts (off := 0) (w := .w64) (by rw [summary_params]; decide) (by decide)
  obtain ⟨hload0, hint0, hp0_lo, hp0_hi⟩ := hload0_all
  have hpre_orig := hpre
  have hSp_orig := hSp
  rcases sz with ⟨t, M, N, K, G, Ks, acc⟩
  have hpre_raw := hpre
  cases acc with
  | true =>
    cases t with
    | normal | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hacc_in, _⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hacc_in
    | mGroupedContiguous | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec] at hpre_raw
  | false =>
    cases t with
    | normal | batched =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | mGroupedMasked =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | kGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨_, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, _, _, hgt_in, _⟩
      dsimp only [GemmType.code] at hgt_in
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params] at hgt_in
    | mGroupedContiguous =>
      dsimp only [LoweredSpec.of, MemSpec.of, memSpec, sm100_bf16_gemm_impl_spec,
        Spec.TensorLayout.withBox, Spec.Lowering.lower] at hpre_raw
      rcases hpre_raw with ⟨hSpecPre, hLow⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hLow
      rcases hLow with ⟨_, _, hgl_in, _, _, _, _, hM_in, hN_in, hK_in, hG_in, _, _, hGrid_in, _, _, hHolds_in⟩
      lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hM_in hN_in hK_in hG_in hGrid_in
      have hp8_eq : paramInt L 8 .w32 = (M : ℤ) := by omega
      have hN_eq : N = 4096 := by omega
      have hK_eq : K = 4096 := by omega
      have hG_eq : G = 4 := by omega
      have hgx_eq : L.nctaid.x = 148 := by omega
      have hgy_eq : L.nctaid.y = 1 := by omega
      have hgz_eq : L.nctaid.z = 1 := by omega
      have hHolds_toInt : (eval binding params L M₀
          ((Layout.Expr.lt 0 (Layout.Expr.var "shape_m")).and
            ((Layout.Expr.lt 0 (Layout.Expr.var "shape_n")).and
              ((Layout.Expr.lt 0 (Layout.Expr.var "shape_k")).and
                (((Layout.Expr.var "shape_m").lt 2147483648).and
                  (((Layout.Expr.var "shape_n").lt 2147483648).and
                    ((Layout.Expr.var "shape_k").lt 2147483648))))))).bind SrcValue.toInt = some 1 := by
        have hH0 : SrcValue.Same (eval binding params L M₀
            ((Layout.Expr.lt 0 (Layout.Expr.var "shape_m")).and
              ((Layout.Expr.lt 0 (Layout.Expr.var "shape_n")).and
                ((Layout.Expr.lt 0 (Layout.Expr.var "shape_k")).and
                  (((Layout.Expr.var "shape_m").lt 2147483648).and
                    (((Layout.Expr.var "shape_n").lt 2147483648).and
                      ((Layout.Expr.var "shape_k").lt 2147483648))))))) (some (.int 1)) := by
          have h := hHolds_in PUnit.unit
          simp only [absent, srcValue, HasSpecEntryType.specEntryType, SpecEntryType.type,
            SpecEntryType.lower, Bool.false_eq_true, Bool.false_and, ↓reduceIte, ↓reduceDIte,
            Option.isNone_some, cast_eq] at h
          exact h
        cases he : eval binding params L M₀ _ with
        | none => rw [he] at hH0; dsimp only [SrcValue.Same] at hH0; cases hH0
        | some sv =>
          rw [he] at hH0
          cases sv with
          | int z =>
            simp only [SrcValue.Same, Option.some.injEq, SrcValue.int.injEq] at hH0
            subst hH0; rfl
          | pointer _ _ | str _ => dsimp only [SrcValue.Same] at hH0; cases hH0
          | real _ => exact False.elim (eval_and_ne_real he)
      obtain ⟨-, ⟨v1, hv1, hv1_ne⟩⟩ := eval_and_of_toInt hHolds_toInt (by decide)
      obtain ⟨-, ⟨v2, hv2, hv2_ne⟩⟩ := eval_and_of_toInt hv1 hv1_ne
      obtain ⟨-, ⟨v3, hv3, hv3_ne⟩⟩ := eval_and_of_toInt hv2 hv2_ne
      obtain ⟨⟨va3, hva3, hva3_ne⟩, -⟩ := eval_and_of_toInt hv3 hv3_ne
      have hM_lt : M < 2 ^ 31 := by
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint8] at hva3
        split_ifs at hva3 with hlt
        · omega
        · cases hva3; exact absurd rfl hva3_ne
      rw [hp8_eq] at hload8
      dsimp only [memSpec, MemSpec.of] at hSp_orig
      obtain ⟨_, _, _, _, _, hall⟩ := hSp_orig
      have hgl_eq : (glBaseOf L : ℤ) = paramInt L 0 .w64 := by
        dsimp only [glBaseOf]; exact Int.toNat_of_nonneg hp0_lo
      have hgl_lt : glBaseOf L < 2 ^ 64 := by simp only [Width.bits] at hp0_hi; omega
      have hload0' : L.param.load 0 .w64 = some (.int (glBaseOf L : ℤ)) := by rw [hgl_eq]; exact hload0
      have hint0' : MemRead.intAt? L.param 0 .w64 = some (glBaseOf L : ℤ) := by rw [hgl_eq]; exact hint0
      refine ⟨rfl, rfl, hN_eq, hK_eq, hG_eq, hM_lt, hload8, hgl_lt, hload0', hint0', hgx_eq, hgy_eq, hgz_eq, ?_⟩
      intro hM_pos
      have ⟨hmem, _, _, htmaps, _, _, _⟩ := hall { t := .mGroupedContiguous, M, N, K, G, Ks, accumulate := false } s i hpre_orig
      obtain ⟨ht_in, _⟩ := htmaps _ rfl
      dsimp only [sm100_bf16_gemm_impl_spec] at ht_in
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at ht_in
      rcases ht_in with ⟨ha_map, hb_map, _, _, hd_map, _⟩
      have hma : ∃ ma : TensorMap, L.tmaps 64 = some ma ∧ ma.elem = .w16 ∧ ma.dims = [4096, M] ∧
          ma.wellFormed = true ∧ ma.base < 2 ^ 64 ∧
          ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
        have hv := ha_map.1 _ rfl ⟨⟨0, hM_pos⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩ "tensor_map_a" rfl _ 0 (.float .bf16) rfl
          (params[5]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨ma, hma_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : ma.dims = [4096, M] := by
          cases hd0 : ma.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hK_eq] at hext'
                cases hext'; rfl
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 64 ma hma_eq
        obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
        rw [hdims] at hslen
        have hsa : ∃ sa : Nat, ma.strides = [sa] ∧ sa % 16 = 0 ∧ sa < 2 ^ 40 := by
          cases hs : ma.strides with
          | nil => simp [hs] at hslen
          | cons sa ss => cases ss with
            | nil => exact ⟨sa, rfl, hsf sa (by simp [hs])⟩
            | cons _ _ => simp [hs] at hslen
        have helem' : ma.elem = .w16 := by
          change some Width.w16 = some ma.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨ma, hma_eq, helem', hdims, hmw.1, hmw.2.1, hsa⟩
      have hmb : ∃ mb : TensorMap, L.tmaps 192 = some mb ∧ mb.elem = .w16 ∧ mb.dims = [4096, 16384] ∧
          mb.wellFormed = true ∧ mb.base < 2 ^ 64 ∧
          ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
        have hv := hb_map.1 _ rfl ⟨⟨0, show 0 < G by omega⟩, ⟨0, show 0 < N by omega⟩, ⟨0, show 0 < K by omega⟩, ⟨⟩⟩
          "tensor_map_b" rfl _ 0 (.float .bf16) rfl
          (params[6]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨mb, hmb_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : mb.dims = [4096, 16384] := by
          cases hd0 : mb.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq, hK_eq, hG_eq] at hext'
                cases hext'; rfl
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 192 mb hmb_eq
        obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
        rw [hdims] at hslen
        have hsb : ∃ sb : Nat, mb.strides = [sb] ∧ sb % 16 = 0 ∧ sb < 2 ^ 40 := by
          cases hs : mb.strides with
          | nil => simp [hs] at hslen
          | cons sb ss => cases ss with
            | nil => exact ⟨sb, rfl, hsf sb (by simp [hs])⟩
            | cons _ _ => simp [hs] at hslen
        have helem' : mb.elem = .w16 := by
          change some Width.w16 = some mb.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨mb, hmb_eq, helem', hdims, hmw.1, hmw.2.1, hsb⟩
      have hmd : ∃ md : TensorMap, L.tmaps 320 = some md ∧ md.elem = .w16 ∧ md.dims = [4096, M] ∧
          md.wellFormed = true ∧ md.base < 2 ^ 64 ∧
          ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
        have hv := hd_map.1 _ rfl
          ⟨⟨0, show 0 < GemmType.dGroups G .mGroupedContiguous by simp [GemmType.dGroups]⟩, ⟨0, hM_pos⟩, ⟨0, show 0 < N by omega⟩, ⟨⟩⟩
          "tensor_map_cd" rfl _ 0 (.float .bf16) rfl
          (params[7]'(by decide)) (List.getElem_mem _) rfl
        obtain ⟨md, hmd_eq, helem, _, _, hext⟩ := hv
        have hext' := hext _ rfl
        have hdims : md.dims = [4096, M] := by
          cases hd0 : md.dims with
          | nil => simp [hd0] at hext'
          | cons d0 ds => cases ds with
            | nil => simp [hd0] at hext'
            | cons d1 ds2 => cases ds2 with
              | nil =>
                lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hd0, hN_eq] at hext'
                cases hext'; rfl
              | cons _ _ => simp [hd0] at hext'
        have hmw := hT 320 md hmd_eq
        obtain ⟨hslen, hsf⟩ := tma_wellFormed_stride_facts hmw.1
        rw [hdims] at hslen
        have hsd : ∃ sd : Nat, md.strides = [sd] ∧ sd % 16 = 0 ∧ sd < 2 ^ 40 := by
          cases hs : md.strides with
          | nil => simp [hs] at hslen
          | cons sd ss => cases ss with
            | nil => exact ⟨sd, rfl, hsf sd (by simp [hs])⟩
            | cons _ _ => simp [hs] at hslen
        have helem' : md.elem = .w16 := by
          change some Width.w16 = some md.elem at helem; exact (Option.some.inj helem).symm
        exact ⟨md, hmd_eq, helem', hdims, hmw.1, hmw.2.1, hsd⟩
      have hgl_all : ∀ m : Nat, m < M →
          glBaseOf L + m * 4 + 4 ≤ 2 ^ 64 ∧
          ∃ v : Nat, v < 2 ^ 32 ∧ M₀.load (glBaseOf L + m * 4) .w32 = some (.int (v : ℤ)) ∧
            (toSigned .w32 (v : ℤ) = -1 ∨ (0 ≤ toSigned .w32 (v : ℤ) ∧ toSigned .w32 (v : ℤ) < 4)) := by
        intro m hm
        have hval_gl := hSpecPre.1.2 ⟨m, hm⟩
        have hmem_in := (hmem _ rfl).1
        dsimp only [sm100_bf16_gemm_impl_spec] at hmem_in
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hmem_in
        have hgl_mem := hmem_in.2.2.1
        have hgl_addr : eval binding params L M₀
            ((Layout.Expr.var "grouped_layout").add (Layout.Expr.lit (m : ℤ))) =
            some (.pointer ((glBaseOf L + m * 4 : ℕ) : ℤ) (.int .w32 true)) := by
          lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0, ← hgl_eq]
          push_cast; ring
        have hgl_cell : (glBaseOf L + m * 4 : ℕ) + 4 ≤ 2 ^ 64 := by
          have hc := hgl_mem _ rfl ⟨⟨m, hm⟩, ⟨⟩⟩ ((glBaseOf L + m * 4 : ℕ) : ℤ) (.int .w32 true) .w32 hgl_addr rfl
          simp only [Width.bytes] at hc; omega
        have hgl_elem := hgl_in ⟨⟨m, hm⟩, ⟨⟩⟩
        lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0, ← hgl_eq] at hgl_elem
        have haddr_eq : ((glBaseOf L : ℤ) + (m : ℤ) * 4) = ((glBaseOf L + m * 4 : ℕ) : ℤ) := by push_cast; ring
        rw [haddr_eq] at hgl_elem
        simp only [Int.natCast_nonneg, not_lt_of_ge, ↓reduceIte, Int.toNat_natCast] at hgl_elem
        cases h_intAt : MemRead.intAt? M₀ (glBaseOf L + m * 4) .w32 with
        | none => simp [h_intAt] at hgl_elem
        | some vz =>
          simp [h_intAt] at hgl_elem
          have hld : M₀.load (glBaseOf L + m * 4) .w32 = some (.int vz) := by
            unfold MemRead.intAt? at h_intAt
            cases h : M₀.load (glBaseOf L + m * 4) .w32 with
            | none => simp [h] at h_intAt
            | some val =>
              cases val with
              | int z => simp [h] at h_intAt; subst h_intAt; rfl
              | num _ _ | pair _ _ => simp [h] at h_intAt
          have hv_fit := hM (glBaseOf L + m * 4) .w32 vz hld
          simp only [Width.bits] at hv_fit
          refine ⟨hgl_cell, vz.toNat, by omega, ?_, ?_⟩
          · simpa [Int.toNat_of_nonneg hv_fit.1] using hld
          · rw [Int.toNat_of_nonneg hv_fit.1]
            have hts : toSigned .w32 vz = signedBits .w32 vz := by
              simp only [toSigned, signedBits, Width.bits]
              split_ifs <;> omega
            rw [hts, hgl_elem]
            have hvv : i.problem.grouped_layout ⟨m, hm⟩ = -1 ∨
                (0 ≤ i.problem.grouped_layout ⟨m, hm⟩ ∧ i.problem.grouped_layout ⟨m, hm⟩ < (G : ℤ)) := hval_gl.1
            rcases hvv with h1 | ⟨h1, h2⟩
            · exact .inl h1
            · exact .inr ⟨h1, lt_of_lt_of_eq h2 (by exact_mod_cast hG_eq)⟩
      exact ⟨hma, hmb, hmd, hgl_all⟩

/-! ## 4. Outer Loop & 1D-Swizzled Tile Coordinate Evaluators -/

private theorem eval_outer_loop {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cx : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cx < 148)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ))) :
    let mBlk : Nat := (sz.M + 255) / 256
    let numBlocks : Nat := mBlk * 32
    evalInt env M₀ t0 = some (mBlk : ℤ) ∧
    evalInt env M₀ t1 = some (numBlocks : ℤ) ∧
    evalInt env M₀ t2 = some (if cx < numBlocks then 1 else 0) ∧
    HoldsIn env M₀ t27 ∧
    (cx < numBlocks →
      let q : Nat := (numBlocks - cx - 1) / 148
      evalInt env M₀ t26 = some ((q + 1 : ℕ) : ℤ)) := by
  intro mBlk numBlocks
  have hM_lt := F.hM_lt
  have hmBlk_hi : mBlk ≤ 2 ^ 23 := by dsimp [mBlk]; omega
  have hnb_hi : numBlocks ≤ 2 ^ 28 := by dsimp [numBlocks]; omega
  have hpM_e : evalInt env M₀ (.var (.param 8 .w32)) = some (sz.M : ℤ) := by simp [evalInt, SymTerm.evalVal, hpM]
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx]
  have ht0 : evalInt env M₀ t0 = some (mBlk : ℤ) := by
    dsimp only [t0]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.var (.param 8 .w32)) (.const 255)) =
        some ((sz.M + 255 : ℕ) : ℤ) := by
      rw [evalInt_add32 hpM_e (evalInt_const env M₀ 255), Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (8 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) hadd, Option.some.injEq]; dsimp [mBlk]; omega
  have ht1 : evalInt env M₀ t1 = some (numBlocks : ℤ) := by
    dsimp only [t1]
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t0 (.const (5 : ℕ))) = _
    rw [evalInt_shl32 (by decide) ht0, Option.some.injEq]; dsimp [numBlocks]; push_cast; omega
  have ht2 : evalInt env M₀ t2 = some (if cx < numBlocks then 1 else 0) := by
    dsimp only [t2]
    have hge := evalInt_setp_u (c := .ge) (w := .w32) hcx_e ht1
    rw [evalInt_pnot hge, Option.some.injEq]
    simp only [Cmp.eval]
    by_cases h : cx < numBlocks
    · have : ¬ ((cx : ℤ) ≥ (numBlocks : ℤ)) := by omega
      simp [h, this]
    · have : (cx : ℤ) ≥ (numBlocks : ℤ) := by omega
      simp [h, this]
  have hnot := evalInt_not_b32 hcx_e (by omega)
  set d : Nat := (numBlocks + (2 ^ 32 - 1 - cx)) % 2 ^ 32
  have hd_lt : d < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hadd_not : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t1
      (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) = some (d : ℤ) := by
    rw [evalInt_add32 ht1 hnot, Option.some.injEq]; dsimp [d]
  have hshr1 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩)
      (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) (.const 2)) =
      some ((d / 4 : ℕ) : ℤ) := by
    change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (2 : ℕ))) = _
    rw [evalInt_shr32_u (by decide) hadd_not, Option.some.injEq]; omega
  have hmulhi := evalInt_mulHi_u32 hshr1 (evalInt_const env M₀ 464320789) (by omega) (by decide)
  set q' : Nat := (d / 4 * 464320789 / 2 ^ 32) / 4
  have hq'_lt : q' < 2 ^ 32 := by
    dsimp only [q']
    have h1 : d / 4 < 2 ^ 30 := by omega
    have h2 : d / 4 * 464320789 < 2 ^ 30 * 464320789 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
    omega
  have ht25 : evalInt env M₀ t25 = some (q' : ℤ) := by
    dsimp only [t25]
    have hshr2 : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩)
        (.app2 (.ibin .mulHi ⟨.u, .w32⟩)
          (.app2 (.shr ⟨.u, .w32⟩)
            (.app2 (.ibin .add ⟨.s, .w32⟩) t1 (.app1 (.iun .not ⟨.b, .w32⟩) (.var (.sreg .ctaidX)))) (.const 2))
          (.const 464320789)) (.const 2)) = some (q' : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) _ (.const (2 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) hmulhi, Option.some.injEq]
      dsimp only [q']; omega
    exact evalInt_cvt_u32_u64_nat hshr2 hq'_lt
  have ht27 : HoldsIn env M₀ t27 := by
    dsimp only [t27]
    have hc1 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩) (.const 0) t25) = some 1 := by
      rw [evalInt_setp_s (c := .le) (w := .w64) (evalInt_const env M₀ 0) ht25,
        toSigned_eq_self (w := .w64) (by decide) (by simp [Width.bits]),
        toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega), Option.some.injEq]
      simp [Cmp.eval]
    have hrem1 : evalInt env M₀ (.app2 (.ibin .rem ⟨.s, .w64⟩) t25 (.const 1)) = some 0 := by
      have h := evalInt_rem_s64 (d := 1) ht25 (by omega) (by omega) (by decide) (by decide)
      simpa using h
    have hc2 : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩)
        (.app2 (.ibin .rem ⟨.s, .w64⟩) t25 (.const 1)) (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .eq) (w := .w64) hrem1 (evalInt_const env M₀ 0)]
      simp [toSigned, Cmp.eval]
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t25) = some (q' : ℤ) := by
      rw [evalInt_mulLo64 (evalInt_const env M₀ 1) ht25, Option.some.injEq]; omega
    have hc3 : evalInt env M₀ (.app2 (.setp .le ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t25) (.const 4294967295)) = some 1 := by
      rw [evalInt_setp_s (c := .le) (w := .w64) hmul (evalInt_const env M₀ 4294967295),
        toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w64) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
    have h12 : evalInt env M₀ (.app2 (.pbin .and) (.app2 (.setp .le ⟨.s, .w64⟩) (.const 0) t25)
        (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t25 (.const 1)) (.const 0))) = some 1 := by
      rw [evalInt_pbin_and hc1 hc2]; rfl
    have h123 : evalInt env M₀ (.app2 (.pbin .and)
        (.app2 (.pbin .and) (.app2 (.setp .le ⟨.s, .w64⟩) (.const 0) t25)
          (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) t25 (.const 1)) (.const 0)))
        (.app2 (.setp .le ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const 1) t25) (.const 4294967295))) = some 1 := by
      rw [evalInt_pbin_and h12 hc3]; rfl
    exact evalVal_of_evalInt h123
  refine ⟨ht0, ht1, ht2, ht27, fun hcx_nb => ?_⟩
  intro q
  have hd_eq : d = numBlocks - cx - 1 := by dsimp [d]; omega
  have hq'_eq : q' = q := by
    dsimp only [q', q]; rw [hd_eq]
    have hmag := nat_magic_div148 (numBlocks - cx - 1) (by omega)
    simpa [show (2 ^ 32 : Nat) = 4294967296 by decide] using hmag
  rw [hq'_eq] at ht25
  dsimp only [t26]
  rw [evalInt_add64 ht25 (evalInt_const env M₀ 1), Option.some.injEq]; push_cast; omega

private theorem eval_bIdx_of_iter0 {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {cx iter0 : Nat} (hcx_lt : cx < 148) (hbIdx_hi : cx + iter0 * 148 < 2 ^ 28)
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ))) :
    let bIdx : Nat := cx + iter0 * 148
    evalInt env M₀ t3 = some (bIdx : ℤ) ∧
    evalInt env M₀ t4 = some (bIdx : ℤ) := by
  intro bIdx
  have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx]
  have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit0]
  have ht3 : evalInt env M₀ t3 = some (bIdx : ℤ) := by
    dsimp only [t3]
    have hsub := evalInt_sub64_b hit0_e (evalInt_const env M₀ 1)
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩)
        (.app2 (.ibin .sub ⟨.b, .w64⟩) (.var (.iter 0)) (.const 1)) (.const 1)) =
        some (((iter0 : ℤ) - 1) % 2 ^ 32) := by
      rw [evalInt_mulLo32 hsub (evalInt_const env M₀ 1), Option.some.injEq]
      have : (((iter0 : ℤ) - 1) % 2 ^ 64 * 1) % 2 ^ 32 = ((iter0 : ℤ) - 1) % 2 ^ 32 := by omega
      exact this
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) (.var (.iter 0)) (.const 1)) (.const 1))
        (.const 1)) = some (iter0 : ℤ) := by
      rw [evalInt_add32 hmul (evalInt_const env M₀ 1), Option.some.injEq]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
      have : ((iter0 : ℤ) - 1 + 1) = (iter0 : ℤ) := by ring
      rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [evalInt_madLo32 hadd (evalInt_const env M₀ 148) hcx_e, Option.some.injEq]
    dsimp [bIdx]; push_cast; omega
  have ht4 : evalInt env M₀ t4 = some (bIdx : ℤ) := by
    dsimp only [t4]
    have heq := evalInt_setp_b (c := .eq) (w := .w64) hit0_e (evalInt_const env M₀ 0)
    rw [evalInt_selp heq hcx_e ht3, Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
    by_cases h0 : iter0 = 0
    · subst h0; simp [bIdx]
    · simp [h0]
  exact ⟨ht3, ht4⟩

private theorem eval_tile_coords {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cx iter0 : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cx < 148)
    (hcx_nb : cx < ((sz.M + 255) / 256) * 32)
    (hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cx - 1) / 148 + 1)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ))) :
    let mBlk : Nat := (sz.M + 255) / 256
    let bIdx : Nat := cx + iter0 * 148
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    0 < sz.M ∧ bIdx < mBlk * 32 ∧ 1 ≤ gSize ∧ gSize ≤ 8 ∧ nBlk < 32 ∧ mOff < gSize ∧ mBase + mOff < mBlk ∧
    evalInt env M₀ t4 = some (bIdx : ℤ) ∧
    evalInt env M₀ t6 = some (mBase : ℤ) ∧
    evalInt env M₀ t7 = some (gSize : ℤ) ∧
    evalInt env M₀ t8 = some (nBlk : ℤ) ∧
    evalInt env M₀ t9 = some ((nBlk * 128 : ℕ) : ℤ) ∧
    evalInt env M₀ t13 = some (mOff : ℤ) ∧
    evalInt env M₀ t14 = some (((mBase + mOff) * 256 : ℕ) : ℤ) := by
  intro mBlk bIdx mBase gSize nBlk mOff
  have hM_lt := F.hM_lt
  have hM_pos : 0 < sz.M := by omega
  have hmBlk_lo : 1 ≤ mBlk := by dsimp [mBlk]; omega
  have hmBlk_hi : mBlk ≤ 2 ^ 23 := by dsimp [mBlk]; omega
  have hbIdx_lt : bIdx < mBlk * 32 := by
    have : iter0 ≤ (mBlk * 32 - cx - 1) / 148 := by omega
    have hmul : iter0 * 148 ≤ mBlk * 32 - cx - 1 := by
      have h1 := Nat.mul_le_mul_right 148 this
      have h2 := Nat.div_mul_le_self (mBlk * 32 - cx - 1) 148
      omega
    dsimp [bIdx]; omega
  have hbIdx_hi : bIdx < 2 ^ 28 := by omega
  have hmBase_lt : mBase < mBlk := by dsimp [mBase]; omega
  have hgSize_lo : 1 ≤ gSize := by dsimp [gSize]; omega
  have hgSize_hi : gSize ≤ 8 := Nat.min_le_right _ _
  have hmOff_lt : mOff < gSize := Nat.mod_lt _ (by omega)
  have hmSum_lt : mBase + mOff < mBlk := by dsimp [gSize] at hmOff_lt; omega
  have hnBlk_lt : nBlk < 32 := by
    dsimp only [nBlk, gSize]
    by_cases hle : mBlk - mBase ≤ 8
    · rw [Nat.min_eq_left hle]
      have hrem_lt : bIdx % 256 < (mBlk - mBase) * 32 := by
        have h1 : mBase * 32 = (bIdx / 256) * 256 := by dsimp [mBase]; omega
        have h2 : (bIdx / 256) * 256 + bIdx % 256 = bIdx := by
          have := Nat.div_add_mod bIdx 256; omega
        have h3 : mBase * 32 + (mBlk - mBase) * 32 = mBlk * 32 := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hmBase_lt)]
        omega
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hrem_lt)
    · rw [Nat.min_eq_right (by omega)]
      have : bIdx % 256 < 256 := Nat.mod_lt bIdx (by decide)
      omega
  obtain ⟨ht0, _, _, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
  obtain ⟨_, ht4⟩ := eval_bIdx_of_iter0 hcx_lt hbIdx_hi hcx hit0
  have ht5 : evalInt env M₀ t5 = some ((bIdx % 65536 : ℕ) : ℤ) := evalInt_cvt_u32_u16 ht4
  have ht6 : evalInt env M₀ t6 = some (mBase : ℤ) := by
    dsimp only [t6]
    have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t4 (.const 5)) = some ((bIdx / 32 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) t4 (.const (5 : ℕ))) = _
      rw [evalInt_shr32_u (by decide) ht4, Option.some.injEq]; omega
    rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    rw [Int.toNat_natCast, show (134217720 : ℤ).toNat = 134217720 from rfl,
      nat_and_134217720 (bIdx / 32) (by omega)]
    dsimp [mBase]; omega
  have ht7 : evalInt env M₀ t7 = some (gSize : ℤ) := by
    dsimp only [t7]
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 t6) = some ((mBlk - mBase : ℕ) : ℤ) := by
      rw [evalInt_sub32 ht0 ht6, Option.some.injEq]; omega
    have hmin := evalInt_min_u32 hsub (evalInt_const env M₀ 8) (by omega) (by decide)
    rw [evalInt_cvt_u32_u16 hmin, Option.some.injEq]; dsimp [gSize]; omega
  have ht5_and : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) t5 (.const 255)) = some ((bIdx % 256 : ℕ) : ℤ) := by
    rw [evalInt_and_b16 ht5 (evalInt_const env M₀ 255) (by omega) (by decide), Option.some.injEq]
    rw [nat_and_255]; omega
  have ht8 : evalInt env M₀ t8 = some (nBlk : ℤ) := by
    dsimp only [t8]
    exact evalInt_div_u16 ht5_and ht7 (by omega) (by omega) (by omega)
  have ht9 : evalInt env M₀ t9 = some ((nBlk * 128 : ℕ) : ℤ) := by
    dsimp only [t9]
    exact evalInt_mulWide_u16 ht8 (evalInt_const env M₀ 128) (by omega) (by decide)
  have ht13 : evalInt env M₀ t13 = some (mOff : ℤ) := by
    dsimp only [t13]
    have hmul_lt : nBlk * gSize ≤ bIdx % 256 := by
      dsimp only [nBlk]; rw [Nat.mul_comm]; exact Nat.mul_div_le (bIdx % 256) gSize
    have hmul : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w16⟩) t8 t7) = some ((nBlk * gSize : ℕ) : ℤ) :=
      evalInt_mulLo_s16 ht8 ht7 (by omega) (by omega) (by have := Nat.mod_lt bIdx (by decide : 0 < 256); omega)
    have hsub_nat : nBlk * gSize ≤ bIdx % 65536 := by
      have : bIdx % 256 ≤ bIdx % 65536 := by omega
      omega
    have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) t5 (.app2 (.ibin .mulLo ⟨.s, .w16⟩) t8 t7)) =
        some ((bIdx % 65536 - nBlk * gSize : ℕ) : ℤ) := by
      rw [evalInt_sub_s16_wrap ht5 hmul (by omega) (by omega), Option.some.injEq]; omega
    have hcvt := evalInt_cvt_u16_u32 hsub (by omega)
    rw [evalInt_and32_b hcvt (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
    rw [Int.toNat_natCast, show (255 : ℤ).toNat = 255 from rfl, nat_and_255]
    have hrem : bIdx % 256 - nBlk * gSize = mOff := by
      dsimp only [nBlk, mOff]
      have hdm := Nat.div_add_mod (bIdx % 256) gSize
      rw [Nat.mul_comm] at hdm; omega
    have hmod256 : (bIdx % 65536 - nBlk * gSize) % 256 = bIdx % 256 - nBlk * gSize := by
      have h2 : bIdx % 65536 - nBlk * gSize = (bIdx % 65536 / 256) * 256 + (bIdx % 256 - nBlk * gSize) := by omega
      rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod256, hrem]
  have ht14 : evalInt env M₀ t14 = some (((mBase + mOff) * 256 : ℕ) : ℤ) := by
    dsimp only [t14]
    have hadd : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t6 t13) = some ((mBase + mOff : ℕ) : ℤ) := by
      rw [evalInt_add32 ht6 ht13, Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (8 : ℕ))) = _
    rw [evalInt_shl32 (by decide) hadd, Option.some.injEq]; push_cast; omega
  exact ⟨hM_pos, hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, hmSum_lt,
    ht4, ht6, ht7, ht8, ht9, ht13, ht14⟩

/-! ## 5. Spec Layout Pointer Evaluators (`d`, `a`, `b`, `grouped_layout`) -/

private theorem d_eval_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {md : TensorMap} {sd : Nat}
    {row col : Nat}
    (ht : sz.t = .mGroupedContiguous) (hacc : sz.accumulate = false) (hN : sz.N = 4096)
    (hmd : L.tmaps 320 = some md) (hsd : md.strides = [sd]) (hsd16 : sd % 16 = 0)
    (hrow : row < sz.M) (hcol : col < 4096)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view : TensorLayout (Outcome ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz)),
      layout.outputs[0]? = some view ∧
      ∃ fl : view.shape.Tensor Layout.Expr, view.f_layout = some fl ∧
      view.shape.InShape [0, (row : ℤ), (col : ℤ)] ∧
      ∀ e : view.shape.Index, e.toInts = [0, (row : ℤ), (col : ℤ)] →
        eval binding params L M₀ (view.var[e] + fl[e]) =
          some (.pointer ((md.base + col * 2 + row * sd : ℕ) : ℤ) (.float .bf16)) := by
  rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
  dsimp only at ht hacc hN hrow ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_bf16_gemm_impl_spec] at hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ⟨⟨by decide, by dsimp only [GemmType.dGroups]; omega⟩,
    ⟨by omega, by dsimp only; omega⟩, ⟨by omega, by dsimp only; omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨eg, em, en, ⟨⟩⟩
  dsimp only [Shape.Index.toInts] at he
  injection he with _ he1
  injection he1 with hm_eq he2
  injection he2 with hn_eq _
  have hem : em.val = row := by omega
  have hen : en.val = col := by omega
  have hstr_b : binding ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj256ELj128ELj64ELj4ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb1ELb0ELNS_8GemmTypeE1ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC__param_7" 0 (.stride 0 2) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_cd").add
      (((Layout.Expr.lit (em.val : ℤ)).mul ((Layout.Expr.var "tensor_map_cd.stride").get (Layout.Expr.lit 1))).add
        (Layout.Expr.lit (en.val : ℤ)))) =
    some (.pointer ((md.base + col * 2 + row * sd : ℕ) : ℤ) (.float .bf16))
  rw [hem, hen]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hmd, hsd]
  have hsd2 : sd / 2 * 2 = sd := by omega
  have hnat : md.base + (row * (sd / 2) + col) * 2 = md.base + col * 2 + row * sd := by
    rw [Nat.add_mul, Nat.mul_assoc, hsd2]; ring
  exact_mod_cast hnat

private theorem gl_eval_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {row : Nat}
    (ht : sz.t = .mGroupedContiguous) (hacc : sz.accumulate = false)
    (hint0 : MemRead.intAt? L.param 0 .w64 = some (glBaseOf L : ℤ))
    (hrow : row < sz.M)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[2]? = some view ∧
      ∃ fl : view.shape.Tensor Layout.Expr, view.f_layout = some fl ∧
      view.shape.InShape [(row : ℤ)] ∧
      ∀ e : view.shape.Index, e.toInts = [(row : ℤ)] →
        eval binding params L M₀ (view.var[e] + fl[e]) =
          some (.pointer ((glBaseOf L + row * 4 : ℕ) : ℤ) (.int .w32 true)) := by
  rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
  dsimp only at ht hacc hrow ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_bf16_gemm_impl_spec] at hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ⟨⟨by omega, by dsimp only; omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨em, ⟨⟩⟩
  dsimp only [Shape.Index.toInts] at he
  injection he with hm_eq _
  have hem : em.val = row := by omega
  change eval binding params L M₀
    ((Layout.Expr.var "grouped_layout").add (Layout.Expr.lit (em.val : ℤ))) =
    some (.pointer ((glBaseOf L + row * 4 : ℕ) : ℤ) (.int .w32 true))
  rw [hem]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params, hint0]
  push_cast; ring

private theorem a_eval_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {ma : TensorMap} {sa : Nat}
    {row kIdx : Nat}
    (ht : sz.t = .mGroupedContiguous) (hacc : sz.accumulate = false) (hK : sz.K = 4096)
    (hma : L.tmaps 64 = some ma) (hsa : ma.strides = [sa]) (hsa16 : sa % 16 = 0)
    (hrow : row < sz.M) (hk : kIdx < 4096)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[0]? = some view ∧
      ∃ fl : view.shape.Tensor Layout.Expr, view.f_layout = some fl ∧
      view.shape.InShape [(row : ℤ), (kIdx : ℤ)] ∧
      ∀ e : view.shape.Index, e.toInts = [(row : ℤ), (kIdx : ℤ)] →
        eval binding params L M₀ (view.var[e] + fl[e]) =
          some (.pointer ((ma.base + kIdx * 2 + row * sa : ℕ) : ℤ) (.float .bf16)) := by
  rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
  dsimp only at ht hacc hK hrow ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_bf16_gemm_impl_spec] at hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ⟨⟨by omega, by dsimp only; omega⟩, ⟨by omega, by dsimp only; omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨em, ek, ⟨⟩⟩
  dsimp only [Shape.Index.toInts] at he
  injection he with hm_eq he1
  injection he1 with hk_eq _
  have hem : em.val = row := by omega
  have hek : ek.val = kIdx := by omega
  have hstr_b : binding ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj256ELj128ELj64ELj4ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb1ELb0ELNS_8GemmTypeE1ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC__param_5" 0 (.stride 0 2) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_a").add
      (((Layout.Expr.lit (em.val : ℤ)).mul ((Layout.Expr.var "tensor_map_a.stride").get (Layout.Expr.lit 1))).add
        (Layout.Expr.lit (ek.val : ℤ)))) =
    some (.pointer ((ma.base + kIdx * 2 + row * sa : ℕ) : ℤ) (.float .bf16))
  rw [hem, hek]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hma, hsa]
  have hsa2 : sa / 2 * 2 = sa := by omega
  have hnat : ma.base + (row * (sa / 2) + kIdx) * 2 = ma.base + kIdx * 2 + row * sa := by
    rw [Nat.add_mul, Nat.mul_assoc, hsa2]; ring
  exact_mod_cast hnat

private theorem b_eval_ptr {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {mb : TensorMap} {sb : Nat}
    {gIdx row kIdx : Nat}
    (ht : sz.t = .mGroupedContiguous) (hacc : sz.accumulate = false) (hN : sz.N = 4096) (hK : sz.K = 4096) (hG : sz.G = 4)
    (hmb : L.tmaps 192 = some mb) (hsb : mb.strides = [sb]) (hsb16 : sb % 16 = 0)
    (hg : gIdx < 4) (hrow : row < 4096) (hk : kIdx < 4096)
    (layout : Spec.Layout ((memSpec (𝕜 := 𝕜)).State sz) ((memSpec (𝕜 := 𝕜)).In sz) ((memSpec (𝕜 := 𝕜)).Out sz))
    (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout) :
    ∃ view : TensorLayout ((memSpec (𝕜 := 𝕜)).State sz × (memSpec (𝕜 := 𝕜)).In sz),
      layout.inputs[1]? = some view ∧
      ∃ fl : view.shape.Tensor Layout.Expr, view.f_layout = some fl ∧
      view.shape.InShape [(gIdx : ℤ), (row : ℤ), (kIdx : ℤ)] ∧
      ∀ e : view.shape.Index, e.toInts = [(gIdx : ℤ), (row : ℤ), (kIdx : ℤ)] →
        eval binding params L M₀ (view.var[e] + fl[e]) =
          some (.pointer ((mb.base + kIdx * 2 + (gIdx * 4096 + row) * sb : ℕ) : ℤ) (.float .bf16)) := by
  rcases sz with ⟨t', M', N', K', G', Ks', acc'⟩
  dsimp only at ht hacc hN hK hG ⊢; subst ht; subst hacc
  dsimp only [memSpec, MemSpec.of, sm100_bf16_gemm_impl_spec] at hlay ⊢
  injection hlay with hlay_eq; subst hlay_eq
  refine ⟨_, rfl, _, rfl, ⟨⟨by omega, by dsimp only; omega⟩, ⟨by omega, by dsimp only; omega⟩,
    ⟨by omega, by dsimp only; omega⟩, trivial⟩, ?_⟩
  intro e he
  rcases e with ⟨eg, en, ek, ⟨⟩⟩
  dsimp only [Shape.Index.toInts] at he
  injection he with hg_eq he1
  injection he1 with hn_eq he2
  injection he2 with hk_eq _
  have heg : eg.val = gIdx := by omega
  have hen : en.val = row := by omega
  have hek : ek.val = kIdx := by omega
  have hstr_b : binding ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1)).toString =
      some (.tensorMap "_ZN9deep_gemm20sm100_bf16_gemm_implILN4cute4UMMA5MajorE0ELS3_0ELj0ELj4096ELj4096ELj256ELj128ELj64ELj4ELj128ELj128ELj128ELj4ELj128ELj128ELj1ELb0ELj148ELj256ELb1ELb0ELNS_8GemmTypeE1ELb0EN7cutlass10bfloat16_tENS_8epilogue9operators8IdentityELm100EEEvPijjjT23_14CUtensorMap_stSC_SC__param_6" 0 (.stride 0 2) (.int .w64 true)) := rfl
  change eval binding params L M₀
    ((Layout.Expr.var "tensor_map_b").add
      ((Layout.Expr.var "kMajorB").ite
        ((Layout.Expr.lit (en.val : ℤ)).add
          ((((Layout.Expr.lit (eg.val : ℤ)).mul (Layout.Expr.lit (K' : ℤ))).add (Layout.Expr.lit (ek.val : ℤ))).mul
            ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1))))
        (((((Layout.Expr.lit (eg.val : ℤ)).mul (Layout.Expr.lit (N' : ℤ))).add (Layout.Expr.lit (en.val : ℤ))).mul
            ((Layout.Expr.var "tensor_map_b.stride").get (Layout.Expr.lit 1))).add
          (Layout.Expr.lit (ek.val : ℤ))))) =
    some (.pointer ((mb.base + kIdx * 2 + (gIdx * 4096 + row) * sb : ℕ) : ℤ) (.float .bf16))
  rw [heg, hen, hek, hN]
  lowered_simp [↓reduceSrcVarFast, ↓reduceBindingIsSome, srcVarFromOpt, params,
    hstr_b, Option.isSome_some, hmb, hsb]
  have hsb2 : sb / 2 * 2 = sb := by omega
  have hnat : mb.base + ((gIdx * 4096 + row) * (sb / 2) + kIdx) * 2 = mb.base + kIdx * 2 + (gIdx * 4096 + row) * sb := by
    rw [Nat.add_mul, Nat.mul_assoc, hsb2]; ring
  exact_mod_cast hnat

/-! ## 6. Shared Write & Read Core Evaluators -/

private theorem eval_write_common {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {md : TensorMap} {sd : Nat}
    {env : Var → Option (Val 𝕜)} {cx iter0 iter1 box : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cx < 148)
    (hcx_nb : cx < ((sz.M + 255) / 256) * 32)
    (hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cx - 1) / 148 + 1)
    (hiter1_lt : iter1 < 8)
    (hbox_lt : box < 1024)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ)))
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ)))
    (hbox : env .boxElem = some (.int (box : ℤ)))
    (hmd_base : env (.tmapBase 320) = some (.int (md.base : ℤ)))
    (hmd_str : env (.tmapStride 320 1) = some (.int (sd : ℤ)))
    (hmd_d0 : env (.tmapDim 320 0) = some (.int 4096))
    (hmd_d1 : env (.tmapDim 320 1) = some (.int (sz.M : ℤ)))
    (hmd_b : md.base < 2 ^ 64) (hsd16 : sd % 16 = 0) (hsd_lt : sd < 2 ^ 40) :
    let mBlk : Nat := (sz.M + 255) / 256
    let bIdx : Nat := cx + iter0 * 148
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let nBlk : Nat := (bIdx % 256) / gSize
    let mOff : Nat := (bIdx % 256) % gSize
    let col0 : Nat := nBlk * 128 + box % 64
    let col1 : Nat := nBlk * 128 + 64 + box % 64
    let row0 : Nat := (mBase + mOff) * 256 + iter1 * 32 + (box / 64) % 16
    let row1 : Nat := (mBase + mOff) * 256 + iter1 * 32 + 16 + (box / 64) % 16
    col0 < 4096 ∧ col1 < 4096 ∧
    evalInt env M₀ t12 = some 1 ∧
    evalInt env M₀ t39 = some 1 ∧
    evalInt env M₀ t19 = some (if row0 < sz.M then 1 else 0) ∧
    evalInt env M₀ t46 = some (if row1 < sz.M then 1 else 0) ∧
    evalInt env M₀ t20 = some (col0 : ℤ) ∧
    evalInt env M₀ t40 = some (col1 : ℤ) ∧
    evalInt env M₀ t22 = some (row0 : ℤ) ∧
    evalInt env M₀ t47 = some (row1 : ℤ) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t21 t24) = some (((md.base + col0 * 2 + row0 * sd : ℕ) : ℤ) % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t41 t24) = some (((md.base + col1 * 2 + row0 * sd : ℕ) : ℤ) % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t21 t48) = some (((md.base + col0 * 2 + row1 * sd : ℕ) : ℤ) % 2 ^ 64) ∧
    evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t41 t48) = some (((md.base + col1 * 2 + row1 * sd : ℕ) : ℤ) % 2 ^ 64) := by
  intro mBlk bIdx mBase gSize nBlk mOff col0 col1 row0 row1
  obtain ⟨_, _, _, _, hnBlk_lt, _, hmSum_lt, _, _, _, _, ht9, _, ht14⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter0_lt hpM hcx hit0
  change nBlk < 32 at hnBlk_lt
  change mBase + mOff < mBlk at hmSum_lt
  change evalInt env M₀ t9 = some ((nBlk * 128 : ℕ) : ℤ) at ht9
  change evalInt env M₀ t14 = some (((mBase + mOff) * 256 : ℕ) : ℤ) at ht14
  have hM_lt := F.hM_lt
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by simp [evalInt, SymTerm.evalVal, hbox]
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  have hbase_e : evalInt env M₀ (.var (.tmapBase 320)) = some (md.base : ℤ) := by simp [evalInt, SymTerm.evalVal, hmd_base]
  have hstr_e : evalInt env M₀ (.var (.tmapStride 320 1)) = some (sd : ℤ) := by simp [evalInt, SymTerm.evalVal, hmd_str]
  have hd0_e : evalInt env M₀ (.var (.tmapDim 320 0)) = some 4096 := by simp [evalInt, SymTerm.evalVal, hmd_d0]
  have hd1_e : evalInt env M₀ (.var (.tmapDim 320 1)) = some (sz.M : ℤ) := by simp [evalInt, SymTerm.evalVal, hmd_d1]
  have ht10 : evalInt env M₀ t10 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t10]
    have h := evalInt_rem_u32 (d := 64) hbox_e (by omega) (by decide) (by decide)
    rw [h, Option.some.injEq]; omega
  have hcol0_lt : col0 < 4096 := by dsimp only [col0]; omega
  have hcol1_lt : col1 < 4096 := by dsimp only [col1]; omega
  have ht11 : evalInt env M₀ t11 = some (col0 : ℤ) := by
    dsimp only [t11]; rw [evalInt_add32 ht9 ht10, Option.some.injEq]; dsimp only [col0]; push_cast; omega
  have ht38 : evalInt env M₀ t38 = some (col1 : ℤ) := by
    dsimp only [t38]
    have hor : evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t9 (.const 64)) = some ((nBlk * 128 + 64 : ℕ) : ℤ) := by
      change evalInt env M₀ (.app2 (.ibin .or ⟨.b, .w32⟩) t9 (.const ((64 : ℕ) : ℤ))) = _
      rw [evalInt_or32_b (m := 64) ht9 (by omega) (by decide), nat_or_64_of_mul128]
    rw [evalInt_add32 hor ht10, Option.some.injEq]; dsimp only [col1]; push_cast; omega
  have ht12 : evalInt env M₀ t12 = some 1 := by
    dsimp only [t12]
    have h1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t11 (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .ge) (w := .w32) ht11 (evalInt_const env M₀ 0),
        toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp [Cmp.eval]
    have h2 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t11 (.var (.tmapDim 320 0))) = some 1 := by
      rw [evalInt_setp_u (c := .lt) (w := .w32) ht11 hd0_e, Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
    rw [evalInt_pbin_and h1 h2]; rfl
  have ht39 : evalInt env M₀ t39 = some 1 := by
    dsimp only [t39]
    have h1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t38 (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .ge) (w := .w32) ht38 (evalInt_const env M₀ 0),
        toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp [Cmp.eval]
    have h2 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t38 (.var (.tmapDim 320 0))) = some 1 := by
      rw [evalInt_setp_u (c := .lt) (w := .w32) ht38 hd0_e, Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]; split_ifs <;> omega
    rw [evalInt_pbin_and h1 h2]; rfl
  have ht15 : evalInt env M₀ t15 = some ((iter1 * 32 : ℕ) : ℤ) := by
    dsimp only [t15]
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 2)) = some ((iter1 * 2 : ℕ) : ℤ) := by
      rw [evalInt_mulLo32 hit1_e (evalInt_const env M₀ 2), Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (4 : ℕ))) = _
    rw [evalInt_shl32 (by decide) hm, Option.some.injEq]; push_cast; omega
  have ht16 : evalInt env M₀ t16 = some ((box / 64 : ℕ) : ℤ) := by
    dsimp only [t16]
    have h := evalInt_div_u32 (d := 64) hbox_e (by omega) (by omega) (by decide)
    rw [h, Option.some.injEq]; omega
  have ht17 : evalInt env M₀ t17 = some (((box / 64) % 16 : ℕ) : ℤ) := by
    dsimp only [t17]
    have h := evalInt_rem_u32 (d := 16) ht16 (by omega) (by decide) (by decide)
    rw [h, Option.some.injEq]; omega
  have hmSum_hi : (mBase + mOff) * 256 + 256 ≤ 2 ^ 31 := by dsimp only [mBlk] at hmSum_lt; omega
  have hrow0_s32 : row0 < 2 ^ 31 := by dsimp only [row0]; omega
  have hrow1_s32 : row1 < 2 ^ 31 := by dsimp only [row1]; omega
  have ht18 : evalInt env M₀ t18 = some (row0 : ℤ) := by
    dsimp only [t18]
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t14 t15) =
        some (((mBase + mOff) * 256 + iter1 * 32 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht14 ht15, Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha1 ht17, Option.some.injEq]; dsimp only [row0]; push_cast; omega
  have ht45 : evalInt env M₀ t45 = some (row1 : ℤ) := by
    dsimp only [t45]
    have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t15 t14) =
        some (((mBase + mOff) * 256 + iter1 * 32 : ℕ) : ℤ) := by
      rw [evalInt_add32 ht15 ht14, Option.some.injEq]; push_cast; omega
    have ha2 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) t15 t14) (.const 16)) =
        some (((mBase + mOff) * 256 + iter1 * 32 + 16 : ℕ) : ℤ) := by
      rw [evalInt_add32 ha1 (evalInt_const env M₀ 16), Option.some.injEq]; push_cast; omega
    rw [evalInt_add32 ha2 ht17, Option.some.injEq]; dsimp only [row1]; push_cast; omega
  have ht19 : evalInt env M₀ t19 = some (if row0 < sz.M then 1 else 0) := by
    dsimp only [t19]
    have h1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t18 (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .ge) (w := .w32) ht18 (evalInt_const env M₀ 0),
        toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp [Cmp.eval]
    have h2 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t18 (.var (.tmapDim 320 1))) =
        some (if row0 < sz.M then 1 else 0) := by
      rw [evalInt_setp_u (c := .lt) (w := .w32) ht18 hd1_e, Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      by_cases hr : row0 < sz.M <;> simp [hr]
    rw [evalInt_pbin_and h1 h2]
    by_cases hr : row0 < sz.M <;> simp [hr]
  have ht46 : evalInt env M₀ t46 = some (if row1 < sz.M then 1 else 0) := by
    dsimp only [t46]
    have h1 : evalInt env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) t45 (.const 0)) = some 1 := by
      rw [evalInt_setp_s (c := .ge) (w := .w32) ht45 (evalInt_const env M₀ 0),
        toSigned_eq_self (w := .w32) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w32) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp [Cmp.eval]
    have h2 : evalInt env M₀ (.app2 (.setp .lt ⟨.u, .w32⟩) t45 (.var (.tmapDim 320 1))) =
        some (if row1 < sz.M then 1 else 0) := by
      rw [evalInt_setp_u (c := .lt) (w := .w32) ht45 hd1_e, Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      by_cases hr : row1 < sz.M <;> simp [hr]
    rw [evalInt_pbin_and h1 h2]
    by_cases hr : row1 < sz.M <;> simp [hr]
  have ht20 : evalInt env M₀ t20 = some (col0 : ℤ) := evalInt_cvt_s32_s64_nat ht11 (by omega)
  have ht40 : evalInt env M₀ t40 = some (col1 : ℤ) := evalInt_cvt_s32_s64_nat ht38 (by omega)
  have ht22 : evalInt env M₀ t22 = some (row0 : ℤ) := evalInt_cvt_s32_s64_nat ht18 hrow0_s32
  have ht47 : evalInt env M₀ t47 = some (row1 : ℤ) := evalInt_cvt_s32_s64_nat ht45 hrow1_s32
  have ht23 : evalInt env M₀ t23 = some (sd : ℤ) := by
    dsimp only [t23]
    have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 320 1)) (.const 2)) =
        some ((sd / 2 : ℕ) : ℤ) := by
      have h := evalInt_div_u64 (d := 2) hstr_e (by omega) (by omega) (by decide)
      rw [h, Option.some.injEq]; omega
    rw [evalInt_mulLo64 hdiv (evalInt_const env M₀ 2), Option.some.injEq]; omega
  have hmul_c0 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t20 (.const 2)) = some ((col0 * 2 : ℕ) : ℤ) := by
    rw [evalInt_mulLo64 ht20 (evalInt_const env M₀ 2), Option.some.injEq]; push_cast; omega
  have hmul_c1 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩) t40 (.const 2)) = some ((col1 * 2 : ℕ) : ℤ) := by
    rw [evalInt_mulLo64 ht40 (evalInt_const env M₀ 2), Option.some.injEq]; push_cast; omega
  have ht21 : evalInt env M₀ t21 = some (((md.base + col0 * 2 : ℕ) : ℤ) % 2 ^ 64) := by
    dsimp only [t21]; rw [evalInt_add64 hbase_e hmul_c0, Option.some.injEq]; push_cast; rfl
  have ht41 : evalInt env M₀ t41 = some (((md.base + col1 * 2 : ℕ) : ℤ) % 2 ^ 64) := by
    dsimp only [t41]; rw [evalInt_add64 hbase_e hmul_c1, Option.some.injEq]; push_cast; rfl
  have ht24 : evalInt env M₀ t24 = some (((row0 * sd : ℕ) : ℤ) % 2 ^ 64) := by
    dsimp only [t24]; rw [evalInt_mulLo64 ht22 ht23, Option.some.injEq]; push_cast; rfl
  have ht48 : evalInt env M₀ t48 = some (((row1 * sd : ℕ) : ℤ) % 2 ^ 64) := by
    dsimp only [t48]; rw [evalInt_mulLo64 ht47 ht23, Option.some.injEq]; push_cast; rfl
  have ha00 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t21 t24) =
      some (((md.base + col0 * 2 + row0 * sd : ℕ) : ℤ) % 2 ^ 64) := by
    rw [evalInt_add64 ht21 ht24, Option.some.injEq, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    push_cast; rfl
  have ha10 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t41 t24) =
      some (((md.base + col1 * 2 + row0 * sd : ℕ) : ℤ) % 2 ^ 64) := by
    rw [evalInt_add64 ht41 ht24, Option.some.injEq, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    push_cast; rfl
  have ha01 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t21 t48) =
      some (((md.base + col0 * 2 + row1 * sd : ℕ) : ℤ) % 2 ^ 64) := by
    rw [evalInt_add64 ht21 ht48, Option.some.injEq, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    push_cast; rfl
  have ha11 : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) t41 t48) =
      some (((md.base + col1 * 2 + row1 * sd : ℕ) : ℤ) % 2 ^ 64) := by
    rw [evalInt_add64 ht41 ht48, Option.some.injEq, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
    push_cast; rfl
  exact ⟨hcol0_lt, hcol1_lt, ht12, ht39, ht19, ht46, ht20, ht40, ht22, ht47, ha00, ha10, ha01, ha11⟩

private theorem eval_gl_branch {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {env : Var → Option (Val 𝕜)} {cx iter0 : Nat}
    (F : PreFacts L M₀ sz)
    (hcx_lt : cx < 148)
    (hcx_nb : cx < ((sz.M + 255) / 256) * 32)
    (hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cx - 1) / 148 + 1)
    (hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)))
    (hp0 : env (.param 0 .w64) = some (.int (glBaseOf L : ℤ)))
    (hcx : env (.sreg .ctaidX) = some (.int (cx : ℤ)))
    (hit0 : env (.iter 0) = some (.int (iter0 : ℤ))) :
    let mBlk : Nat := (sz.M + 255) / 256
    let bIdx : Nat := cx + iter0 * 148
    let mBase : Nat := (bIdx / 256) * 8
    let gSize : Nat := min (mBlk - mBase) 8
    let mOff : Nat := (bIdx % 256) % gSize
    let mStart : Nat := (mBase + mOff) * 256
    mStart < sz.M ∧ glBaseOf L + mStart * 4 + 4 ≤ 2 ^ 64 ∧
    evalInt env M₀ t55 = some ((glBaseOf L + mStart * 4 : ℕ) : ℤ) ∧
    evalInt env M₀ t62 = some (mStart : ℤ) ∧
    (∃ gEff : Nat, gEff < 4 ∧
      evalInt env M₀ (.app3 .selp t76 (.app2 (.shl ⟨.b, .w32⟩) t75 (.const 12)) (.const 0)) = some ((gEff * 4096 : ℕ) : ℤ) ∧
      evalInt env M₀ (.app3 .selp t76 (.app1 (.cvt true .w32 false .w64 .w64) t75) (.const 0)) = some (gEff : ℤ)) := by
  intro mBlk bIdx mBase gSize mOff mStart
  obtain ⟨hM_pos, hbIdx_lt, hgSize_lo, hgSize_hi, hnBlk_lt, hmOff_lt, hmSum_lt,
    ht4, ht6, ht7, ht8, _, ht13, ht14⟩ :=
    eval_tile_coords F hcx_lt hcx_nb hiter0_lt hpM hcx hit0
  change mBase + mOff < mBlk at hmSum_lt
  have hM_lt := F.hM_lt
  have hmStart_lt : mStart < sz.M := by dsimp only [mStart, mBlk] at hmSum_lt ⊢; omega
  obtain ⟨_, _, _, hgl_all⟩ := F.hmaps_of_pos hM_pos
  obtain ⟨hgl_mem_le, v, hv_lt, hgl_load, hv_valid⟩ := hgl_all mStart hmStart_lt
  have hp0_e : evalInt env M₀ (.var (.param 0 .w64)) = some (glBaseOf L : ℤ) := by simp [evalInt, SymTerm.evalVal, hp0]
  have ht55 : evalInt env M₀ t55 = some ((glBaseOf L + mStart * 4 : ℕ) : ℤ) := by
    dsimp only [t55]
    have hmw : evalInt env M₀ (.app2 (.mulWide ⟨.u, .w32⟩) t14 (.const 4)) = some ((mStart * 4 : ℕ) : ℤ) :=
      evalInt_mulWide_u32 ht14 (evalInt_const env M₀ 4) (by omega) (by decide)
    rw [evalInt_add64 hp0_e hmw, Option.some.injEq]
    exact int_nat_add_mod64 (by omega)
  have hbranch : ∀ (a : SymTerm) (x : Nat), x < mBlk * 32 → evalInt env M₀ a = some (x : ℤ) →
      let mb := (x / 256) * 8
      let gs := min (mBlk - mb) 8
      let mo := (x % 256) % gs
      let sa := SymTerm.app1 (.cvt false .w32 false .w16 .w16) a
      let sb := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) a (.const 5)) (.const 134217720)
      let sc := SymTerm.app1 (.cvt false .w32 false .w16 .w16) (.app2 (.ibin .min ⟨.u, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 sb) (.const 8))
      evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩)
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64)
          (.app2 (.ibin .and ⟨.b, .w32⟩) (.app1 (.cvt false .w16 false .w32 .w32)
            (.app2 (.ibin .sub ⟨.s, .w16⟩) sa (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
              (.app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) sa (.const 255)) sc) sc))) (.const 255))) (.const 256))
        (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt false .w32 false .w64 .w64) sb) (.const 256))) =
        some (((mb + mo) * 256 : ℕ) : ℤ) := by
    intro a x hx ha mb gs mo sa sb sc
    obtain ⟨ht0, _, _, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
    have hmBlk_hi : mBlk ≤ 2 ^ 23 := by dsimp [mBlk]; omega
    have hx_hi : x < 2 ^ 28 := by omega
    have hmb_lt : mb < mBlk := by dsimp [mb]; omega
    have hgs_lo : 1 ≤ gs := by dsimp [gs]; omega
    have hgs_hi : gs ≤ 8 := Nat.min_le_right _ _
    have hmo_lt : mo < gs := Nat.mod_lt _ (by omega)
    have hnb_lt : (x % 256) / gs < 32 := by
      dsimp only [gs]
      by_cases hle : mBlk - mb ≤ 8
      · rw [Nat.min_eq_left hle]
        have hrem_lt : x % 256 < (mBlk - mb) * 32 := by
          have h1 : mb * 32 = (x / 256) * 256 := by dsimp [mb]; omega
          have h2 : (x / 256) * 256 + x % 256 = x := by have := Nat.div_add_mod x 256; omega
          have h3 : mb * 32 + (mBlk - mb) * 32 = mBlk * 32 := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hmb_lt)]
          omega
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hrem_lt)
      · rw [Nat.min_eq_right (by omega)]; have := Nat.mod_lt x (by decide : 0 < 256); omega
    have hsa : evalInt env M₀ sa = some ((x % 65536 : ℕ) : ℤ) := evalInt_cvt_u32_u16 ha
    have hsb : evalInt env M₀ sb = some (mb : ℤ) := by
      dsimp only [sb]
      have hshr : evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const 5)) = some ((x / 32 : ℕ) : ℤ) := by
        change evalInt env M₀ (.app2 (.shr ⟨.u, .w32⟩) a (.const (5 : ℕ))) = _
        rw [evalInt_shr32_u (by decide) ha, Option.some.injEq]; omega
      rw [evalInt_and32_b hshr (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      rw [Int.toNat_natCast, show (134217720 : ℤ).toNat = 134217720 from rfl,
        nat_and_134217720 (x / 32) (by omega)]
      dsimp [mb]; omega
    have hsc : evalInt env M₀ sc = some (gs : ℤ) := by
      dsimp only [sc]
      have hsub : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w32⟩) t0 sb) = some ((mBlk - mb : ℕ) : ℤ) := by
        rw [evalInt_sub32 ht0 hsb, Option.some.injEq]; omega
      have hmin := evalInt_min_u32 hsub (evalInt_const env M₀ 8) (by omega) (by decide)
      rw [evalInt_cvt_u32_u16 hmin, Option.some.injEq]; dsimp [gs]; omega
    have hsa_and : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w16⟩) sa (.const 255)) = some ((x % 256 : ℕ) : ℤ) := by
      rw [evalInt_and_b16 hsa (evalInt_const env M₀ 255) (by omega) (by decide), Option.some.injEq]
      rw [nat_and_255]; omega
    have hdiv : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) sa (.const 255)) sc) =
        some (((x % 256) / gs : ℕ) : ℤ) :=
      evalInt_div_u16 hsa_and hsc (by omega) (by omega) (by omega)
    have hmul_le : ((x % 256) / gs) * gs ≤ x % 256 := by rw [Nat.mul_comm]; exact Nat.mul_div_le (x % 256) gs
    have hmul16 : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
        (.app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) sa (.const 255)) sc) sc) =
        some ((((x % 256) / gs) * gs : ℕ) : ℤ) :=
      evalInt_mulLo_s16 hdiv hsc (by omega) (by omega) (by have := Nat.mod_lt x (by decide : 0 < 256); omega)
    have hsub16 : evalInt env M₀ (.app2 (.ibin .sub ⟨.s, .w16⟩) sa (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
        (.app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) sa (.const 255)) sc) sc)) =
        some ((x % 65536 - ((x % 256) / gs) * gs : ℕ) : ℤ) := by
      rw [evalInt_sub_s16_wrap hsa hmul16 (by omega) (by omega), Option.some.injEq]; omega
    have hcvt1 := evalInt_cvt_u16_u32 hsub16 (by omega)
    have hand_mo : evalInt env M₀ (.app2 (.ibin .and ⟨.b, .w32⟩) (.app1 (.cvt false .w16 false .w32 .w32)
        (.app2 (.ibin .sub ⟨.s, .w16⟩) sa (.app2 (.ibin .mulLo ⟨.s, .w16⟩)
          (.app2 (.ibin .div ⟨.u, .w16⟩) (.app2 (.ibin .and ⟨.b, .w16⟩) sa (.const 255)) sc) sc))) (.const 255)) =
        some (mo : ℤ) := by
      rw [evalInt_and32_b hcvt1 (by omega) (by omega) (by decide) (by decide), Option.some.injEq]
      rw [Int.toNat_natCast, show (255 : ℤ).toNat = 255 from rfl, nat_and_255]
      have hrem : x % 256 - ((x % 256) / gs) * gs = mo := by
        dsimp only [mo]; have hdm := Nat.div_add_mod (x % 256) gs; rw [Nat.mul_comm] at hdm; omega
      have hmod256 : (x % 65536 - ((x % 256) / gs) * gs) % 256 = x % 256 - ((x % 256) / gs) * gs := by
        have h2 : x % 65536 - ((x % 256) / gs) * gs = (x % 65536 / 256) * 256 + (x % 256 - ((x % 256) / gs) * gs) := by omega
        rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod256, hrem]
    have hcvt_mo := evalInt_cvt_u32_u64_nat hand_mo (by omega)
    have hcvt_mb := evalInt_cvt_u32_u64_nat hsb (by omega)
    have hm1 := evalInt_mulLo64 (bas := .s) hcvt_mo (evalInt_const env M₀ 256)
    have hm2 := evalInt_mulLo64 (bas := .s) hcvt_mb (evalInt_const env M₀ 256)
    rw [evalInt_add64 hm1 hm2, Option.some.injEq]
    have h1 : ((mo : ℤ) * 256) % 2 ^ 64 = ((mo * 256 : ℕ) : ℤ) := by push_cast; omega
    have h2 : ((mb : ℤ) * 256) % 2 ^ 64 = ((mb * 256 : ℕ) : ℤ) := by push_cast; omega
    rw [h1, h2]; push_cast; omega
  have ht62 : evalInt env M₀ t62 = some (mStart : ℤ) := by
    dsimp only [t62]
    have hcx_e : evalInt env M₀ (.var (.sreg .ctaidX)) = some (cx : ℤ) := by simp [evalInt, SymTerm.evalVal, hcx]
    have hit0_e : evalInt env M₀ (.var (.iter 0)) = some (iter0 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit0]
    obtain ⟨ht3, _⟩ := eval_bIdx_of_iter0 hcx_lt (by dsimp [bIdx, mBlk] at hbIdx_lt ⊢; omega) hcx hit0
    have heq : evalInt env M₀ (.app2 (.setp .eq ⟨.s, .w64⟩) (.var (.iter 0)) (.const 0)) =
        some (if iter0 = 0 then 1 else 0) := by
      rw [evalInt_setp_s (c := .eq) (w := .w64) hit0_e (evalInt_const env M₀ 0),
        toSigned_eq_self (w := .w64) (by omega) (by simp [Width.bits]; omega),
        toSigned_eq_self (w := .w64) (by decide) (by simp [Width.bits]), Option.some.injEq]
      simp only [Cmp.eval, decide_eq_true_eq]
      by_cases h0 : iter0 = 0 <;> simp [h0]
    have hbr0 := hbranch (.var (.sreg .ctaidX)) cx hcx_nb hcx_e
    have hbr1 := hbranch t3 bIdx hbIdx_lt ht3
    rw [evalInt_selp heq hbr0 hbr1, Option.some.injEq]
    by_cases h0 : iter0 = 0
    · subst h0; simp only [↓reduceIte, mStart, mBase, mOff, gSize, bIdx, Nat.zero_mul, Nat.add_zero]
    · simp only [h0, ↓reduceIte, mStart, mBase, mOff, gSize]; omega
  have ht75 : evalInt env M₀ t75 = some (v : ℤ) := evalInt_initCell_w32 ht55 hgl_load
  have ht76 : evalInt env M₀ t76 = some (if 0 < toSigned .w32 (v : ℤ) then 1 else 0) := by
    dsimp only [t76]
    rw [evalInt_setp_s (c := .gt) (w := .w32) ht75 (evalInt_const env M₀ 0),
      show toSigned .w32 (0 : ℤ) = 0 by simp [toSigned], Option.some.injEq]
    simp only [Cmp.eval, decide_eq_true_eq]
  have hgEff : ∃ gEff : Nat, gEff < 4 ∧
      evalInt env M₀ (.app3 .selp t76 (.app2 (.shl ⟨.b, .w32⟩) t75 (.const 12)) (.const 0)) = some ((gEff * 4096 : ℕ) : ℤ) ∧
      evalInt env M₀ (.app3 .selp t76 (.app1 (.cvt true .w32 false .w64 .w64) t75) (.const 0)) = some (gEff : ℤ) := by
    have hshl : evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t75 (.const 12)) = some (((v : ℤ) * 2 ^ 12) % 2 ^ 32) := by
      change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) t75 (.const (12 : ℕ))) = _
      exact evalInt_shl32 (by decide) ht75
    have hcvt : evalInt env M₀ (.app1 (.cvt true .w32 false .w64 .w64) t75) = some ((toSigned .w32 (v : ℤ)) % 2 ^ 64) := by
      rw [evalInt_cvt_s32_s64 ht75, Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hv_lt)]
    rcases hv_valid with hneg | ⟨hnn, hlt4⟩
    · refine ⟨0, by decide, ?_, ?_⟩
      · rw [evalInt_selp ht76 hshl (evalInt_const env M₀ 0), Option.some.injEq]
        have : ¬ (0 < toSigned .w32 (v : ℤ)) := by omega
        simp [this]
      · rw [evalInt_selp ht76 hcvt (evalInt_const env M₀ 0), Option.some.injEq]
        have : ¬ (0 < toSigned .w32 (v : ℤ)) := by omega
        simp [this]
    · have hv_eq_ts : (v : ℤ) = toSigned .w32 (v : ℤ) := by
        simp only [toSigned, Width.bits] at hnn hlt4 ⊢
        split_ifs at hnn hlt4 ⊢ <;> omega
      have hv_lt4 : v < 4 := by omega
      by_cases hv0 : v = 0
      · subst hv0
        refine ⟨0, by decide, ?_, ?_⟩
        · rw [evalInt_selp ht76 hshl (evalInt_const env M₀ 0), Option.some.injEq]
          have : ¬ (0 < toSigned .w32 (0 : ℤ)) := by simp [toSigned]; decide
          simp [this]
        · rw [evalInt_selp ht76 hcvt (evalInt_const env M₀ 0), Option.some.injEq]
          have : ¬ (0 < toSigned .w32 (0 : ℤ)) := by simp [toSigned]; decide
          simp [this]
      · refine ⟨v, hv_lt4, ?_, ?_⟩
        · rw [evalInt_selp ht76 hshl (evalInt_const env M₀ 0), Option.some.injEq]
          have hpos : 0 < toSigned .w32 (v : ℤ) := by omega
          simp only [hpos, ↓reduceIte]; push_cast; omega
        · rw [evalInt_selp ht76 hcvt (evalInt_const env M₀ 0), Option.some.injEq]
          have hpos : 0 < toSigned .w32 (v : ℤ) := by omega
          simp only [hpos, ↓reduceIte, ← hv_eq_ts]; omega
  exact ⟨hmStart_lt, hgl_mem_le, ht55, ht62, hgEff⟩

private theorem eval_k_stage {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} {iter1 box : Nat}
    (hiter1_lt : iter1 < 8) (hbox_lt : box < 16384)
    (hit1 : env (.iter 1) = some (.int (iter1 : ℤ)))
    (hbox : env .boxElem = some (.int (box : ℤ)))
    (s : Nat) (hs : s < 8) :
    let kVal : Nat := iter1 * 512 + s * 64 + box % 64
    kVal < 4096 ∧
    evalInt env M₀ (kTerm32 s) = some (kVal : ℤ) ∧
    evalInt env M₀ (kTermIdx s) = some (kVal : ℤ) := by
  intro kVal
  have hit1_e : evalInt env M₀ (.var (.iter 1)) = some (iter1 : ℤ) := by simp [evalInt, SymTerm.evalVal, hit1]
  have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by simp [evalInt, SymTerm.evalVal, hbox]
  have ht10 : evalInt env M₀ t10 = some ((box % 64 : ℕ) : ℤ) := by
    dsimp only [t10]
    have h := evalInt_rem_u32 (d := 64) hbox_e (by omega) (by decide) (by decide)
    rw [h, Option.some.injEq]; omega
  have ht63 : evalInt env M₀ t63 = some ((iter1 * 512 : ℕ) : ℤ) := by
    dsimp only [t63]
    have hm : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 1)) (.const 8)) = some ((iter1 * 8 : ℕ) : ℤ) := by
      rw [evalInt_mulLo32 hit1_e (evalInt_const env M₀ 8), Option.some.injEq]; push_cast; omega
    change evalInt env M₀ (.app2 (.shl ⟨.b, .w32⟩) _ (.const (6 : ℕ))) = _
    rw [evalInt_shl32 (by decide) hm, Option.some.injEq]; push_cast; omega
  have ht72 : evalInt env M₀ t72 = some ((box % 64 : ℕ) : ℤ) := evalInt_cvt_s32_s64_nat ht10 (by omega)
  have ht73 : evalInt env M₀ t73 = some ((iter1 * 512 : ℕ) : ℤ) := by
    dsimp only [t73]
    have hc := evalInt_cvt_s32_s64_nat hit1_e (by omega)
    rw [evalInt_mulLo64 hc (evalInt_const env M₀ 512), Option.some.injEq]; push_cast; omega
  have hk_lt : kVal < 4096 := by dsimp [kVal]; omega
  refine ⟨hk_lt, ?_, ?_⟩
  · cases s with
    | zero =>
      simp only [kTerm32]; rw [evalInt_add32 ht63 ht10, Option.some.injEq]; dsimp [kVal]; push_cast; omega
    | succ s' =>
      simp only [kTerm32]
      have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w32⟩) t63 (.const ((s' + 1) * 64 : ℕ))) =
          some ((iter1 * 512 + (s' + 1) * 64 : ℕ) : ℤ) := by
        rw [evalInt_add32 ht63 (evalInt_const env M₀ _), Option.some.injEq]; push_cast; omega
      rw [evalInt_add32 ha1 ht10, Option.some.injEq]; dsimp [kVal]; push_cast; omega
  · cases s with
    | zero =>
      simp only [kTermIdx]; rw [evalInt_add64 ht72 ht73, Option.some.injEq]; dsimp [kVal]; push_cast; omega
    | succ s' =>
      simp only [kTermIdx]
      have ha1 : evalInt env M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.const ((s' + 1) * 64 : ℕ)) t72) =
          some (((s' + 1) * 64 + box % 64 : ℕ) : ℤ) := by
        rw [evalInt_add64 (evalInt_const env M₀ _) ht72, Option.some.injEq]; push_cast; omega
      rw [evalInt_add64 ha1 ht73, Option.some.injEq]; dsimp [kVal]; push_cast; omega

private theorem read_a_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (stg : Nat) (hstg : stg < 8) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 0
        guard := .app2 (.pbin .and) t2 (.app2 (.pbin .and) (.app2 (.pbin .and)
          (.app2 (.setp .ge ⟨.s, .w32⟩) (kTerm32 stg) (.const 0))
          (.app2 (.setp .lt ⟨.u, .w32⟩) (kTerm32 stg) (.var (.tmapDim 64 0)))) t68)
        addr := .app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 64))
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 stg)) (.const 2))) t70
        bytes := 2
        loop := readLoop
        boxElems := some 16384
        lift := .elems { view := 0, indices := [t71, kTermIdx stg] } 1
        cells := [] } := by
  intro cid t hg
  have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
  have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
  have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨_, _, ht2_base, ht27_base, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
  refine ⟨?_, ?_⟩
  · refine ⟨⟨ht27_base, fun _ _ => trivial⟩, ?_⟩
    intro outers _
    simp [LoopSummary.TripsCounted, readLoop, HoldsIn, SymTerm.evalVal]
  · intro outers hout iter1 hit1 box hbox hguard layout hlay
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        dsimp only [LoopSummary.InIteration, readLoop] at hit1
        obtain ⟨n1, hn1, hiter1_lt_n1⟩ := hit1
        simp only [evalInt, SymTerm.evalVal, Option.some.injEq] at hn1
        have hiter1_lt : iter1 < 8 := by omega
        have hbox_lt : box < 16384 := by simpa [InBox] using hbox
        set env := cutNestedIterBoxEnv cuts L cid t readLoop [iter0] iter1 (some 16384) box
        have hgd1 := holdsIn_pbin_and hguard
        have hgd2 := holdsIn_pbin_and hgd1.2
        have hgd3 := holdsIn_pbin_and hgd2.2
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
        have hit1_env : env (.iter 1) = some (.int (iter1 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
        have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1
          rw [ht2_env, Option.some.injEq] at h1
          by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb
          rw [htr, Option.some.injEq] at hn0; omega
        obtain ⟨hM_pos, _, _, _, _, _, hmSum_lt, _, ht6, _, _, _, ht13, ht14⟩ :=
          eval_tile_coords F hcx_lt hcx_nb hiter0_lt hpM hcx hit0_env
        obtain ⟨⟨ma, hma, _, hma_dims, _, hma_base_lt, sa, hsa, hsa16, hsa_lt⟩, _, _, _⟩ := F.hmaps_of_pos hM_pos
        have hma_base : env (.tmapBase 64) = some (.int (ma.base : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma]
        have hma_str : env (.tmapStride 64 1) = some (.int (sa : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hsa]
        have hma_d1 : env (.tmapDim 64 1) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hma, hma_dims]
        obtain ⟨hk_lt, hk32, hkIdx⟩ := eval_k_stage (M₀ := M₀) hiter1_lt hbox_lt hit1_env hbox_env stg hstg
        set mBlk : Nat := (sz.M + 255) / 256
        set bIdx : Nat := cid.x + iter0 * 148
        set mBase : Nat := (bIdx / 256) * 8
        set gSize : Nat := min (mBlk - mBase) 8
        set mOff : Nat := (bIdx % 256) % gSize
        set row : Nat := (mBase + mOff) * 256 + (box / 64) % 256
        set kVal : Nat := iter1 * 512 + stg * 64 + box % 64
        have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by simp [evalInt, SymTerm.evalVal, hbox_env]
        have ht16 : evalInt env M₀ t16 = some ((box / 64 : ℕ) : ℤ) := by
          dsimp only [t16]; have h := evalInt_div_u32 (d := 64) hbox_e (by omega) (by omega) (by decide)
          rw [h, Option.some.injEq]; omega
        have ht66 : evalInt env M₀ t66 = some (((box / 64) % 256 : ℕ) : ℤ) := by
          dsimp only [t66]; have h := evalInt_rem_u32 (d := 256) ht16 (by omega) (by decide) (by decide)
          rw [h, Option.some.injEq]; omega
        have hM_lt := F.hM_lt
        have hrow_s32 : row < 2 ^ 31 := by dsimp [row, mBlk] at hmSum_lt ⊢; omega
        have ht67 : evalInt env M₀ t67 = some (row : ℤ) := by
          dsimp only [t67]; rw [evalInt_add32 ht14 ht66, Option.some.injEq]; dsimp [row]; push_cast; omega
        have hrow_lt : row < sz.M := by
          have hd1_e : evalInt env M₀ (.var (.tmapDim 64 1)) = some (sz.M : ℤ) := by simp [evalInt, SymTerm.evalVal, hma_d1]
          have h1 := evalInt_eq_one_of_holdsIn hgd3.2
          rw [evalInt_setp_u (c := .lt) (w := .w32) ht67 hd1_e, Option.some.injEq] at h1
          simp only [Cmp.eval, decide_eq_true_eq] at h1
          split_ifs at h1 <;> omega
        have ht71 : evalInt env M₀ t71 = some (row : ℤ) := by
          dsimp only [t71]
          have hc1 := evalInt_cvt_s32_s64_nat ht66 (by omega)
          have hc2 := evalInt_cvt_s32_s64_nat ht13 (by omega)
          have hc3 := evalInt_cvt_s32_s64_nat ht6 (by omega)
          have hm2 := evalInt_mulLo64 (bas := .s) hc2 (evalInt_const env M₀ 256)
          have hm3 := evalInt_mulLo64 (bas := .s) hc3 (evalInt_const env M₀ 256)
          have ha1 := evalInt_add64 (bas := .s) hc1 hm2
          rw [evalInt_add64 ha1 hm3, Option.some.injEq]
          have h2 : ((mOff : ℤ) * 256) % 2 ^ 64 = ((mOff * 256 : ℕ) : ℤ) := by push_cast; omega
          have h3 : ((mBase : ℤ) * 256) % 2 ^ 64 = ((mBase * 256 : ℕ) : ℤ) := by push_cast; omega
          have h1 : (((box / 64 % 256 : ℕ) : ℤ) + ((mOff * 256 : ℕ) : ℤ)) % 2 ^ 64 = (((box / 64) % 256 + mOff * 256 : ℕ) : ℤ) := by
            push_cast; omega
          rw [h2, h3, h1]; dsimp [row]; push_cast; omega
        have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 64))
            (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 stg)) (.const 2))) t70) =
            some (((ma.base + kVal * 2 + row * sa : ℕ) : ℤ) % 2 ^ 64) := by
          have hbase_e : evalInt env M₀ (.var (.tmapBase 64)) = some (ma.base : ℤ) := by simp [evalInt, SymTerm.evalVal, hma_base]
          have hstr_e : evalInt env M₀ (.var (.tmapStride 64 1)) = some (sa : ℤ) := by simp [evalInt, SymTerm.evalVal, hma_str]
          have hkc := evalInt_cvt_s32_s64_nat hk32 (by omega)
          have hkm := evalInt_mulLo64 (bas := .u) hkc (evalInt_const env M₀ 2)
          have ha1 := evalInt_add64 (bas := .u) hbase_e hkm
          have hrc := evalInt_cvt_s32_s64_nat ht67 hrow_s32
          have hsd_e : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
              (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) (.const 2)) = some (sa : ℤ) := by
            have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 64 1)) (.const 2)) = some ((sa / 2 : ℕ) : ℤ) := by
              have h := evalInt_div_u64 (d := 2) hstr_e (by omega) (by omega) (by decide)
              rw [h, Option.some.injEq]; omega
            rw [evalInt_mulLo64 hd (evalInt_const env M₀ 2), Option.some.injEq]; omega
          have ht70_e : evalInt env M₀ t70 = some (((row * sa : ℕ) : ℤ) % 2 ^ 64) := by
            dsimp only [t70]; rw [evalInt_mulLo64 hrc hsd_e, Option.some.injEq]; push_cast; rfl
          rw [evalInt_add64 ha1 ht70_e, Option.some.injEq]
          have hkm_eq : ((kVal : ℤ) * 2) % 2 ^ 64 = ((kVal * 2 : ℕ) : ℤ) := by push_cast; omega
          rw [hkm_eq, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
          push_cast; rfl
        obtain ⟨view, hv, fl, hfl, hsh, hev⟩ := a_eval_ptr F.ht F.hacc F.hK hma hsa hsa16 hrow_lt hk_lt layout hlay
        refine ⟨view, hv, fl, hfl, [(row : ℤ), (kVal : ℤ)], ?_, (((ma.base + kVal * 2 + row * sa : ℕ) : ℤ) % 2 ^ 64), haddr, by decide, ?_⟩
        · simp [ViewElem.indicesAt, ht71, hkIdx, kVal]
        · intro j hj; have hj0 : j = 0 := by omega
          subst hj0; rw [bumpLast_zero_local]
          refine ⟨.inr hsh, fun e he => ?_⟩
          refine ⟨((ma.base + kVal * 2 + row * sa : ℕ) : ℤ), .float .bf16, .w16, hev e he, rfl, rfl, ?_, .inl rfl⟩
          simp

private theorem read_b_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz)
    (stg : Nat) (hstg : stg < 8) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 0
        guard := .app2 (.pbin .and) t2 (.app2 (.pbin .and) (.app2 (.pbin .and)
          (.app2 (.setp .ge ⟨.s, .w32⟩) (kTerm32 stg) (.const 0))
          (.app2 (.setp .lt ⟨.u, .w32⟩) (kTerm32 stg) (.var (.tmapDim 192 0)))) t79)
        addr := .app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 192))
          (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 stg)) (.const 2))) t80
        bytes := 2
        loop := readLoop
        boxElems := some 8192
        lift := .elems { view := 1, indices := [t82, t83, kTermIdx stg] } 1
        cells := [] } := by
  intro cid t hg
  have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
  have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
  have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨_, _, _, ht27_base, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
  refine ⟨?_, ?_⟩
  · refine ⟨⟨ht27_base, fun _ _ => trivial⟩, ?_⟩
    intro outers _
    simp [LoopSummary.TripsCounted, readLoop, HoldsIn, SymTerm.evalVal]
  · intro outers hout iter1 hit1 box hbox hguard layout hlay
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        dsimp only [LoopSummary.InIteration, readLoop] at hit1
        obtain ⟨n1, hn1, hiter1_lt_n1⟩ := hit1
        simp only [evalInt, SymTerm.evalVal, Option.some.injEq] at hn1
        have hiter1_lt : iter1 < 8 := by omega
        have hbox_lt : box < 8192 := by simpa [InBox] using hbox
        set env := cutNestedIterBoxEnv cuts L cid t readLoop [iter0] iter1 (some 8192) box
        have hgd1 := holdsIn_pbin_and hguard
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hp0 : env (.param 0 .w64) = some (.int (glBaseOf L : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload0]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
        have hit1_env : env (.iter 1) = some (.int (iter1 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
        have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1
          rw [ht2_env, Option.some.injEq] at h1
          by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb
          rw [htr, Option.some.injEq] at hn0; omega
        obtain ⟨hM_pos, _, _, _, hnBlk_lt, _, _, _, _, _, ht8, ht9, _, _⟩ :=
          eval_tile_coords F hcx_lt hcx_nb hiter0_lt hpM hcx hit0_env
        obtain ⟨_, _, _, _, gEff, hgEff_lt, hsel_shl, hsel_cvt⟩ :=
          eval_gl_branch F hcx_lt hcx_nb hiter0_lt hpM hp0 hcx hit0_env
        obtain ⟨_, ⟨mb, hmb, _, _, _, _, sb, hsb, hsb16, hsb_lt⟩, _, _⟩ := F.hmaps_of_pos hM_pos
        have hmb_base : env (.tmapBase 192) = some (.int (mb.base : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb]
        have hmb_str : env (.tmapStride 192 1) = some (.int (sb : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, hmb, hsb]
        obtain ⟨hk_lt, hk32, hkIdx⟩ := eval_k_stage (M₀ := M₀) hiter1_lt (by omega) hit1_env hbox_env stg hstg
        set mBlk : Nat := (sz.M + 255) / 256
        set bIdx : Nat := cid.x + iter0 * 148
        set mBase : Nat := (bIdx / 256) * 8
        set gSize : Nat := min (mBlk - mBase) 8
        set nBlk : Nat := (bIdx % 256) / gSize
        set nRow : Nat := nBlk * 128 + (box / 64) % 128
        set flatRow : Nat := gEff * 4096 + nRow
        set kVal : Nat := iter1 * 512 + stg * 64 + box % 64
        have hnRow_lt : nRow < 4096 := by dsimp [nRow]; omega
        have hflat_lt : flatRow < 16384 := by dsimp [flatRow]; omega
        have hbox_e : evalInt env M₀ (.var .boxElem) = some (box : ℤ) := by simp [evalInt, SymTerm.evalVal, hbox_env]
        have ht16 : evalInt env M₀ t16 = some ((box / 64 : ℕ) : ℤ) := by
          dsimp only [t16]; have h := evalInt_div_u32 (d := 64) hbox_e (by omega) (by omega) (by decide)
          rw [h, Option.some.injEq]; omega
        have ht77 : evalInt env M₀ t77 = some (((box / 64) % 128 : ℕ) : ℤ) := by
          dsimp only [t77]; have h := evalInt_rem_u32 (d := 128) ht16 (by omega) (by decide) (by decide)
          rw [h, Option.some.injEq]; omega
        have ht78 : evalInt env M₀ t78 = some (flatRow : ℤ) := by
          dsimp only [t78]
          have ha1 := evalInt_add32 (bas := .s) hsel_shl ht9
          rw [evalInt_add32 ha1 ht77, Option.some.injEq]
          have h1 : (((gEff * 4096 : ℕ) : ℤ) + ((nBlk * 128 : ℕ) : ℤ)) % 2 ^ 32 = ((gEff * 4096 + nBlk * 128 : ℕ) : ℤ) := by
            push_cast; omega
          rw [h1]; dsimp [flatRow, nRow]; push_cast; omega
        have ht81 : evalInt env M₀ t81 = some (flatRow : ℤ) := by
          dsimp only [t81]
          have hc1 := evalInt_cvt_s32_s64_nat ht77 (by omega)
          have hm1 := evalInt_mulLo64 (bas := .s) hsel_cvt (evalInt_const env M₀ 4096)
          have ha1 := evalInt_add64 (bas := .s) hc1 hm1
          have hc8a := evalInt_cvt_u16_u32 ht8 (by omega)
          have hc8b := evalInt_cvt_u32_u64_nat hc8a (by omega)
          have hm2 := evalInt_mulLo64 (bas := .s) hc8b (evalInt_const env M₀ 128)
          rw [evalInt_add64 ha1 hm2, Option.some.injEq]
          have h1 : ((gEff : ℤ) * 4096) % 2 ^ 64 = ((gEff * 4096 : ℕ) : ℤ) := by push_cast; omega
          have h2 : ((nBlk : ℤ) * 128) % 2 ^ 64 = ((nBlk * 128 : ℕ) : ℤ) := by push_cast; omega
          have h3 : (((box / 64 % 128 : ℕ) : ℤ) + ((gEff * 4096 : ℕ) : ℤ)) % 2 ^ 64 = (((box / 64) % 128 + gEff * 4096 : ℕ) : ℤ) := by
            push_cast; omega
          rw [h1, h2, h3]; dsimp [flatRow, nRow]; push_cast; omega
        have ht82 : evalInt env M₀ t82 = some (gEff : ℤ) := by
          dsimp only [t82]
          have h := evalInt_div_s64 (d := 4096) ht81 (by omega) (by omega) (by decide) (by decide)
          rw [h, Option.some.injEq]; dsimp [flatRow]; omega
        have ht83 : evalInt env M₀ t83 = some (nRow : ℤ) := by
          dsimp only [t83]
          have h := evalInt_rem_s64 (d := 4096) ht81 (by omega) (by omega) (by decide) (by decide)
          rw [h, Option.some.injEq]; dsimp [flatRow]; omega
        have haddr : evalInt env M₀ (.app2 (.ibin .add ⟨.u, .w64⟩) (.app2 (.ibin .add ⟨.u, .w64⟩) (.var (.tmapBase 192))
            (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (kTerm32 stg)) (.const 2))) t80) =
            some (((mb.base + kVal * 2 + flatRow * sb : ℕ) : ℤ) % 2 ^ 64) := by
          have hbase_e : evalInt env M₀ (.var (.tmapBase 192)) = some (mb.base : ℤ) := by simp [evalInt, SymTerm.evalVal, hmb_base]
          have hstr_e : evalInt env M₀ (.var (.tmapStride 192 1)) = some (sb : ℤ) := by simp [evalInt, SymTerm.evalVal, hmb_str]
          have hkc := evalInt_cvt_s32_s64_nat hk32 (by omega)
          have hkm := evalInt_mulLo64 (bas := .u) hkc (evalInt_const env M₀ 2)
          have ha1 := evalInt_add64 (bas := .u) hbase_e hkm
          have hrc := evalInt_cvt_s32_s64_nat ht78 (by omega)
          have hsd_e : evalInt env M₀ (.app2 (.ibin .mulLo ⟨.u, .w64⟩)
              (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 2)) (.const 2)) = some (sb : ℤ) := by
            have hd : evalInt env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) (.var (.tmapStride 192 1)) (.const 2)) = some ((sb / 2 : ℕ) : ℤ) := by
              have h := evalInt_div_u64 (d := 2) hstr_e (by omega) (by omega) (by decide)
              rw [h, Option.some.injEq]; omega
            rw [evalInt_mulLo64 hd (evalInt_const env M₀ 2), Option.some.injEq]; omega
          have ht80_e : evalInt env M₀ t80 = some (((flatRow * sb : ℕ) : ℤ) % 2 ^ 64) := by
            dsimp only [t80]; rw [evalInt_mulLo64 hrc hsd_e, Option.some.injEq]; push_cast; rfl
          rw [evalInt_add64 ha1 ht80_e, Option.some.injEq]
          have hkm_eq : ((kVal : ℤ) * 2) % 2 ^ 64 = ((kVal * 2 : ℕ) : ℤ) := by push_cast; omega
          rw [hkm_eq, Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]
          push_cast; rfl
        obtain ⟨view, hv, fl, hfl, hsh, hev⟩ := b_eval_ptr F.ht F.hacc F.hN F.hK F.hG hmb hsb hsb16 hgEff_lt hnRow_lt hk_lt layout hlay
        refine ⟨view, hv, fl, hfl, [(gEff : ℤ), (nRow : ℤ), (kVal : ℤ)], ?_, (((mb.base + kVal * 2 + flatRow * sb : ℕ) : ℤ) % 2 ^ 64), haddr, by decide, ?_⟩
        · simp [ViewElem.indicesAt, ht82, ht83, hkIdx, kVal]
        · intro j hj; have hj0 : j = 0 := by omega
          subst hj0; rw [bumpLast_zero_local]
          refine ⟨.inr hsh, fun e he => ?_⟩
          refine ⟨((mb.base + kVal * 2 + flatRow * sb : ℕ) : ℤ), .float .bf16, .w16, hev e he, rfl, rfl, ?_, .inl rfl⟩
          simp

private theorem read_gl_lands {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    summary.NestedBoxReadEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts
      { site := 0, guard := t54, addr := t55, bytes := 4, loop := readLoop,
        lift := .elems { view := 2, indices := [t62] } 1, cells := [] } := by
  intro cid t hg
  have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
  have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
  have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
    simp [cutThreadEnv, withCutVal, threadEnv]
  obtain ⟨_, _, _, ht27_base, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
  refine ⟨?_, ?_⟩
  · refine ⟨⟨ht27_base, fun _ _ => trivial⟩, ?_⟩
    intro outers _
    simp [LoopSummary.TripsCounted, readLoop, HoldsIn, SymTerm.evalVal]
  · intro outers hout iter1 hit1 box _ hguard layout hlay
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, readLoop] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        set env := cutNestedIterBoxEnv cuts L cid t readLoop [iter0] iter1 none box
        have hgd1 := holdsIn_pbin_and hguard
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hp0 : env (.param 0 .w64) = some (.int (glBaseOf L : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv, F.hload0]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, readLoop]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1
          rw [ht2_env, Option.some.injEq] at h1
          by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb
          rw [htr, Option.some.injEq] at hn0; omega
        obtain ⟨hmStart_lt, hgl_mem_le, ht55, ht62, _⟩ :=
          eval_gl_branch F hcx_lt hcx_nb hiter0_lt hpM hp0 hcx hit0_env
        set mBlk : Nat := (sz.M + 255) / 256
        set bIdx : Nat := cid.x + iter0 * 148
        set mBase : Nat := (bIdx / 256) * 8
        set gSize : Nat := min (mBlk - mBase) 8
        set mOff : Nat := (bIdx % 256) % gSize
        set mStart : Nat := (mBase + mOff) * 256
        obtain ⟨view, hv, fl, hfl, hsh, hev⟩ := gl_eval_ptr F.ht F.hacc F.hint0 hmStart_lt layout hlay
        refine ⟨view, hv, fl, hfl, [(mStart : ℤ)], ?_, ((glBaseOf L + mStart * 4 : ℕ) : ℤ), ht55, by decide, ?_⟩
        · simp [ViewElem.indicesAt, ht62]
        · intro j hj; have hj0 : j = 0 := by omega
          subst hj0; rw [bumpLast_zero_local]
          refine ⟨.inr hsh, fun e he => ?_⟩
          refine ⟨((glBaseOf L + mStart * 4 : ℕ) : ℤ), .int .w32 true, .w32, hev e he, rfl, by decide, ?_, .inl rfl⟩
          simp only [Nat.cast_zero, zero_mul, sub_zero]
          exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)).symm

private theorem writes_land_all {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (F : PreFacts L M₀ sz) :
    ∀ w ∈ summary.writes, summary.NestedBoxWriteEventLands (memSpec (𝕜 := 𝕜)) L M₀ sz s i cuts w := by
  intro w hw
  have hmem : w = summary.writes[0] ∨ w = summary.writes[1] ∨ w = summary.writes[2] ∨ w = summary.writes[3] := by
    dsimp [summary] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  rcases hmem with rfl | rfl | rfl | rfl
  · intro cid t hg
    have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
    have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
    have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨_, _, _, ht27_base, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
    refine ⟨⟨⟨ht27_base, fun _ _ => trivial⟩, fun _ _ => by simp [LoopSummary.TripsCounted, summary, HoldsIn, SymTerm.evalVal]⟩, ?_⟩
    intro outers hout iter1 hit1 box hbox hguard layout hlay
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, summary] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        dsimp only [LoopSummary.InIteration, summary] at hit1
        obtain ⟨n1, hn1, hiter1_lt_n1⟩ := hit1
        simp only [evalInt, SymTerm.evalVal, Option.some.injEq] at hn1
        have hiter1_lt : iter1 < 8 := by omega
        have hbox_lt : box < 1024 := by simpa [InBox, summary] using hbox
        set env := cutNestedIterBoxEnv cuts L cid t writeLoop [iter0] iter1 (some 1024) box
        change HoldsIn env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t12 t19)) at hguard
        have hgd1 := holdsIn_pbin_and hguard
        have hgd2 := holdsIn_pbin_and hgd1.2
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hit1_env : env (.iter 1) = some (.int (iter1 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1; rw [ht2_env, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb; rw [htr, Option.some.injEq] at hn0; omega
        have hM_pos : 0 < sz.M := by omega
        obtain ⟨_, _, ⟨md, hmd, _, hmd_dims, _, hmd_base_lt, sd, hsd, hsd16, hsd_lt⟩, _⟩ := F.hmaps_of_pos hM_pos
        have hmd_base : env (.tmapBase 320) = some (.int (md.base : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd]
        have hmd_str : env (.tmapStride 320 1) = some (.int (sd : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
        have hmd_d0 : env (.tmapDim 320 0) = some (.int 4096) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        have hmd_d1 : env (.tmapDim 320 1) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        obtain ⟨hcol0_lt, _, _, _, ht19, _, ht20, _, ht22, _, ha00, _, _, _⟩ :=
          eval_write_common F hcx_lt hcx_nb hiter0_lt hiter1_lt hbox_lt hpM hcx hit0_env hit1_env hbox_env
            hmd_base hmd_str hmd_d0 hmd_d1 hmd_base_lt hsd16 hsd_lt
        have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + (box / 64) % 16 < sz.M := by
          have h1 := evalInt_eq_one_of_holdsIn hgd2.2; rw [ht19, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        obtain ⟨view, hv, fl, hfl, hsh, hev⟩ := d_eval_ptr F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol0_lt layout hlay
        refine ⟨view, hv, fl, hfl, [0, (((((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + (box / 64) % 16 : ℕ) : ℤ), ((((cid.x + iter0 * 148) % 256) / min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8 * 128 + box % 64 : ℕ) : ℤ)], ?_, _, ha00, by decide, rfl, .inl fun k hk => ?_⟩
        · change ViewElem.indicesAt { view := 0, indices := [.const 0, t22, t20] } env M₀ = _
          simp only [ViewElem.indicesAt, evalInt_const, ht22, ht20, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        · have hk0 : k = 0 := by change k < 1 at hk; omega
          subst hk0; rw [bumpLast_zero_local]
          exact ⟨hsh, fun e he => ⟨_, .float .bf16, .w16, hev e he, rfl, rfl, by simp, .inl rfl⟩⟩
  · intro cid t hg
    have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
    have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
    have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨_, _, _, ht27_base, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
    refine ⟨⟨⟨ht27_base, fun _ _ => trivial⟩, fun _ _ => by simp [LoopSummary.TripsCounted, summary, HoldsIn, SymTerm.evalVal]⟩, ?_⟩
    intro outers hout iter1 hit1 box hbox hguard layout hlay
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, summary] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        dsimp only [LoopSummary.InIteration, summary] at hit1
        obtain ⟨n1, hn1, hiter1_lt_n1⟩ := hit1
        simp only [evalInt, SymTerm.evalVal, Option.some.injEq] at hn1
        have hiter1_lt : iter1 < 8 := by omega
        have hbox_lt : box < 1024 := by simpa [InBox, summary] using hbox
        set env := cutNestedIterBoxEnv cuts L cid t writeLoop [iter0] iter1 (some 1024) box
        change HoldsIn env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t39 t19)) at hguard
        have hgd1 := holdsIn_pbin_and hguard
        have hgd2 := holdsIn_pbin_and hgd1.2
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hit1_env : env (.iter 1) = some (.int (iter1 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1; rw [ht2_env, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb; rw [htr, Option.some.injEq] at hn0; omega
        have hM_pos : 0 < sz.M := by omega
        obtain ⟨_, _, ⟨md, hmd, _, hmd_dims, _, hmd_base_lt, sd, hsd, hsd16, hsd_lt⟩, _⟩ := F.hmaps_of_pos hM_pos
        have hmd_base : env (.tmapBase 320) = some (.int (md.base : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd]
        have hmd_str : env (.tmapStride 320 1) = some (.int (sd : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
        have hmd_d0 : env (.tmapDim 320 0) = some (.int 4096) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        have hmd_d1 : env (.tmapDim 320 1) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        obtain ⟨_, hcol1_lt, _, _, ht19, _, _, ht40, ht22, _, _, ha10, _, _⟩ :=
          eval_write_common F hcx_lt hcx_nb hiter0_lt hiter1_lt hbox_lt hpM hcx hit0_env hit1_env hbox_env
            hmd_base hmd_str hmd_d0 hmd_d1 hmd_base_lt hsd16 hsd_lt
        have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + (box / 64) % 16 < sz.M := by
          have h1 := evalInt_eq_one_of_holdsIn hgd2.2; rw [ht19, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        obtain ⟨view, hv, fl, hfl, hsh, hev⟩ := d_eval_ptr F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol1_lt layout hlay
        refine ⟨view, hv, fl, hfl, [0, (((((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + (box / 64) % 16 : ℕ) : ℤ), ((((cid.x + iter0 * 148) % 256) / min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8 * 128 + 64 + box % 64 : ℕ) : ℤ)], ?_, _, ha10, by decide, rfl, .inl fun k hk => ?_⟩
        · change ViewElem.indicesAt { view := 0, indices := [.const 0, t22, t40] } env M₀ = _
          simp only [ViewElem.indicesAt, evalInt_const, ht22, ht40, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        · have hk0 : k = 0 := by change k < 1 at hk; omega
          subst hk0; rw [bumpLast_zero_local]
          exact ⟨hsh, fun e he => ⟨_, .float .bf16, .w16, hev e he, rfl, rfl, by simp, .inl rfl⟩⟩
  · intro cid t hg
    have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
    have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
    have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨_, _, _, ht27_base, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
    refine ⟨⟨⟨ht27_base, fun _ _ => trivial⟩, fun _ _ => by simp [LoopSummary.TripsCounted, summary, HoldsIn, SymTerm.evalVal]⟩, ?_⟩
    intro outers hout iter1 hit1 box hbox hguard layout hlay
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, summary] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        dsimp only [LoopSummary.InIteration, summary] at hit1
        obtain ⟨n1, hn1, hiter1_lt_n1⟩ := hit1
        simp only [evalInt, SymTerm.evalVal, Option.some.injEq] at hn1
        have hiter1_lt : iter1 < 8 := by omega
        have hbox_lt : box < 1024 := by simpa [InBox, summary] using hbox
        set env := cutNestedIterBoxEnv cuts L cid t writeLoop [iter0] iter1 (some 1024) box
        change HoldsIn env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t12 t46)) at hguard
        have hgd1 := holdsIn_pbin_and hguard
        have hgd2 := holdsIn_pbin_and hgd1.2
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hit1_env : env (.iter 1) = some (.int (iter1 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1; rw [ht2_env, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb; rw [htr, Option.some.injEq] at hn0; omega
        have hM_pos : 0 < sz.M := by omega
        obtain ⟨_, _, ⟨md, hmd, _, hmd_dims, _, hmd_base_lt, sd, hsd, hsd16, hsd_lt⟩, _⟩ := F.hmaps_of_pos hM_pos
        have hmd_base : env (.tmapBase 320) = some (.int (md.base : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd]
        have hmd_str : env (.tmapStride 320 1) = some (.int (sd : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
        have hmd_d0 : env (.tmapDim 320 0) = some (.int 4096) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        have hmd_d1 : env (.tmapDim 320 1) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        obtain ⟨hcol0_lt, _, _, _, _, ht46, ht20, _, _, ht47, _, _, ha01, _⟩ :=
          eval_write_common F hcx_lt hcx_nb hiter0_lt hiter1_lt hbox_lt hpM hcx hit0_env hit1_env hbox_env
            hmd_base hmd_str hmd_d0 hmd_d1 hmd_base_lt hsd16 hsd_lt
        have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + 16 + (box / 64) % 16 < sz.M := by
          have h1 := evalInt_eq_one_of_holdsIn hgd2.2; rw [ht46, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        obtain ⟨view, hv, fl, hfl, hsh, hev⟩ := d_eval_ptr F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol0_lt layout hlay
        refine ⟨view, hv, fl, hfl, [0, (((((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + 16 + (box / 64) % 16 : ℕ) : ℤ), ((((cid.x + iter0 * 148) % 256) / min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8 * 128 + box % 64 : ℕ) : ℤ)], ?_, _, ha01, by decide, rfl, .inl fun k hk => ?_⟩
        · change ViewElem.indicesAt { view := 0, indices := [.const 0, t47, t20] } env M₀ = _
          simp only [ViewElem.indicesAt, evalInt_const, ht47, ht20, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        · have hk0 : k = 0 := by change k < 1 at hk; omega
          subst hk0; rw [bumpLast_zero_local]
          exact ⟨hsh, fun e he => ⟨_, .float .bf16, .w16, hev e he, rfl, rfl, by simp, .inl rfl⟩⟩
  · intro cid t hg
    have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
    have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
    have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨_, _, _, ht27_base, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
    refine ⟨⟨⟨ht27_base, fun _ _ => trivial⟩, fun _ _ => by simp [LoopSummary.TripsCounted, summary, HoldsIn, SymTerm.evalVal]⟩, ?_⟩
    intro outers hout iter1 hit1 box hbox hguard layout hlay
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, summary] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        dsimp only [LoopSummary.InIteration, summary] at hit1
        obtain ⟨n1, hn1, hiter1_lt_n1⟩ := hit1
        simp only [evalInt, SymTerm.evalVal, Option.some.injEq] at hn1
        have hiter1_lt : iter1 < 8 := by omega
        have hbox_lt : box < 1024 := by simpa [InBox, summary] using hbox
        set env := cutNestedIterBoxEnv cuts L cid t writeLoop [iter0] iter1 (some 1024) box
        change HoldsIn env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t39 t46)) at hguard
        have hgd1 := holdsIn_pbin_and hguard
        have hgd2 := holdsIn_pbin_and hgd1.2
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hit1_env : env (.iter 1) = some (.int (iter1 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1; rw [ht2_env, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb; rw [htr, Option.some.injEq] at hn0; omega
        have hM_pos : 0 < sz.M := by omega
        obtain ⟨_, _, ⟨md, hmd, _, hmd_dims, _, hmd_base_lt, sd, hsd, hsd16, hsd_lt⟩, _⟩ := F.hmaps_of_pos hM_pos
        have hmd_base : env (.tmapBase 320) = some (.int (md.base : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd]
        have hmd_str : env (.tmapStride 320 1) = some (.int (sd : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
        have hmd_d0 : env (.tmapDim 320 0) = some (.int 4096) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        have hmd_d1 : env (.tmapDim 320 1) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        obtain ⟨_, hcol1_lt, _, _, _, ht46, _, ht40, _, ht47, _, _, _, ha11⟩ :=
          eval_write_common F hcx_lt hcx_nb hiter0_lt hiter1_lt hbox_lt hpM hcx hit0_env hit1_env hbox_env
            hmd_base hmd_str hmd_d0 hmd_d1 hmd_base_lt hsd16 hsd_lt
        have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + 16 + (box / 64) % 16 < sz.M := by
          have h1 := evalInt_eq_one_of_holdsIn hgd2.2; rw [ht46, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        obtain ⟨view, hv, fl, hfl, hsh, hev⟩ := d_eval_ptr F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol1_lt layout hlay
        refine ⟨view, hv, fl, hfl, [0, (((((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter1 * 32 + 16 + (box / 64) % 16 : ℕ) : ℤ), ((((cid.x + iter0 * 148) % 256) / min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8 * 128 + 64 + box % 64 : ℕ) : ℤ)], ?_, _, ha11, by decide, rfl, .inl fun k hk => ?_⟩
        · change ViewElem.indicesAt { view := 0, indices := [.const 0, t47, t40] } env M₀ = _
          simp only [ViewElem.indicesAt, evalInt_const, ht47, ht40, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
        · have hk0 : k = 0 := by change k < 1 at hk; omega
          subst hk0; rw [bumpLast_zero_local]
          exact ⟨hsh, fun e he => ⟨_, .float .bf16, .w16, hev e he, rfl, rfl, by simp, .inl rfl⟩⟩

private theorem write_in_shape_of_guard {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s : (memSpec (𝕜 := 𝕜)).State sz} {i : (memSpec (𝕜 := 𝕜)).In sz} {cuts : CutVal}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L) (hM : MemIntFits M₀) (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀)
    {w : WriteEventSummary} (hw : w ∈ summary.writes)
    {layout} (hlay : ((memSpec (𝕜 := 𝕜)).spec sz).Layout = some layout)
    {o} (ho : layout.outputs[w.elem.view]? = some o)
    {cid : Dim3} {t : Nat} {outers : List ℕ} {iter box : Nat}
    (hg : InGrid L summary.ntid cid t)
    (hout : LoopSummary.InOuterLoops w.loop (cutThreadEnv cuts L cid t) M₀ outers)
    (hit : LoopSummary.InIteration w.loop (LoopSummary.bindOuters (cutThreadEnv cuts L cid t) outers 0) M₀ iter)
    (hbox : InBox w.boxElems box)
    (hgd : HoldsIn (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ w.guard)
    {idx : List ℤ} (hidx : w.elem.indicesAt (cutNestedIterBoxEnv cuts L cid t w.loop outers iter w.boxElems box) M₀ = some idx) :
    o.shape.InShape idx := by
  have F := extract_preFacts hL hT hM hSp hpre
  have hmem : w = summary.writes[0] ∨ w = summary.writes[1] ∨ w = summary.writes[2] ∨ w = summary.writes[3] := by
    dsimp [summary] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  rcases hmem with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [LoopSummary.InOuterLoops, LoopSummary.InOuters, summary] at hout
    cases outers with
    | nil => exact False.elim hout
    | cons iter0 rest =>
      cases rest with
      | cons _ _ => cases hout.2
      | nil =>
        have hcx_lt : cid.x < 148 := by have := hg.1; rw [F.hgx] at this; exact this
        have hbase_hpM : cutThreadEnv cuts L cid t (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hbase_hcx : cutThreadEnv cuts L cid t (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [cutThreadEnv, withCutVal, threadEnv]
        obtain ⟨_, _, _, _, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
        obtain ⟨⟨n0, hn0, hiter0_lt_n0⟩, _⟩ := hout
        dsimp only [LoopSummary.InIteration, summary] at hit
        obtain ⟨n1, hn1, hiter1_lt_n1⟩ := hit
        simp only [evalInt, SymTerm.evalVal, Option.some.injEq] at hn1
        have hiter1_lt : iter < 8 := by omega
        have hbox_lt : box < 1024 := by simpa [InBox, summary] using hbox
        set env := cutNestedIterBoxEnv cuts L cid t writeLoop [iter0] iter (some 1024) box
        change HoldsIn env M₀ _ at hgd
        have hgd1 := holdsIn_pbin_and hgd
        have hgd2 := holdsIn_pbin_and hgd1.2
        have hpM : env (.param 8 .w32) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
        have hcx : env (.sreg .ctaidX) = some (.int (cid.x : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
        have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hit1_env : env (.iter 1) = some (.int (iter : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
        have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt]
        obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx
        have hcx_nb : cid.x < ((sz.M + 255) / 256) * 32 := by
          have h1 := evalInt_eq_one_of_holdsIn hgd1.1
          rw [ht2_env, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
        have hiter0_lt : iter0 < (((sz.M + 255) / 256) * 32 - cid.x - 1) / 148 + 1 := by
          have htr := htrips_base hcx_nb; rw [htr, Option.some.injEq] at hn0; omega
        have hM_pos : 0 < sz.M := by omega
        obtain ⟨_, _, ⟨md, hmd, _, hmd_dims, _, hmd_base_lt, sd, hsd, hsd16, hsd_lt⟩, _⟩ := F.hmaps_of_pos hM_pos
        have hmd_base : env (.tmapBase 320) = some (.int (md.base : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd]
        have hmd_str : env (.tmapStride 320 1) = some (.int (sd : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
        have hmd_d0 : env (.tmapDim 320 0) = some (.int 4096) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        have hmd_d1 : env (.tmapDim 320 1) = some (.int (sz.M : ℤ)) := by
          simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
        obtain ⟨hcol0_lt, hcol1_lt, _, _, ht19, ht46, ht20, ht40, ht22, ht47, _, _, _, _⟩ :=
          eval_write_common F hcx_lt hcx_nb hiter0_lt hiter1_lt hbox_lt hpM hcx hit0_env hit1_env hbox_env
            hmd_base hmd_str hmd_d0 hmd_d1 hmd_base_lt hsd16 hsd_lt
        change layout.outputs[0]? = some o at ho
        first
        | (have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter * 32 + (box / 64) % 16 < sz.M := by
             have h1 := evalInt_eq_one_of_holdsIn hgd2.2; change evalInt env M₀ t19 = some 1 at h1; rw [ht19, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
           obtain ⟨view, hv, -, -, hsh, -⟩ := d_eval_ptr (M₀ := M₀) F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol0_lt layout hlay
           rw [ho, Option.some.injEq] at hv; subst hv
           change ViewElem.indicesAt { view := 0, indices := [.const 0, t22, t20] } env M₀ = some idx at hidx
           simp only [ViewElem.indicesAt, evalInt_const, ht22, ht20, List.mapM_cons, List.mapM_nil,
             Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
           rw [← hidx]; exact hsh)
        | (have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter * 32 + (box / 64) % 16 < sz.M := by
             have h1 := evalInt_eq_one_of_holdsIn hgd2.2; change evalInt env M₀ t19 = some 1 at h1; rw [ht19, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
           obtain ⟨view, hv, -, -, hsh, -⟩ := d_eval_ptr (M₀ := M₀) F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol1_lt layout hlay
           rw [ho, Option.some.injEq] at hv; subst hv
           change ViewElem.indicesAt { view := 0, indices := [.const 0, t22, t40] } env M₀ = some idx at hidx
           simp only [ViewElem.indicesAt, evalInt_const, ht22, ht40, List.mapM_cons, List.mapM_nil,
             Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
           rw [← hidx]; exact hsh)
        | (have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter * 32 + 16 + (box / 64) % 16 < sz.M := by
             have h1 := evalInt_eq_one_of_holdsIn hgd2.2; change evalInt env M₀ t46 = some 1 at h1; rw [ht46, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
           obtain ⟨view, hv, -, -, hsh, -⟩ := d_eval_ptr (M₀ := M₀) F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol0_lt layout hlay
           rw [ho, Option.some.injEq] at hv; subst hv
           change ViewElem.indicesAt { view := 0, indices := [.const 0, t47, t20] } env M₀ = some idx at hidx
           simp only [ViewElem.indicesAt, evalInt_const, ht47, ht20, List.mapM_cons, List.mapM_nil,
             Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
           rw [← hidx]; exact hsh)
        | (have hrow_lt : (((cid.x + iter0 * 148) / 256) * 8 + ((cid.x + iter0 * 148) % 256) % min ((sz.M + 255) / 256 - ((cid.x + iter0 * 148) / 256) * 8) 8) * 256 + iter * 32 + 16 + (box / 64) % 16 < sz.M := by
             have h1 := evalInt_eq_one_of_holdsIn hgd2.2; change evalInt env M₀ t46 = some 1 at h1; rw [ht46, Option.some.injEq] at h1; by_contra hge; simp [hge] at h1
           obtain ⟨view, hv, -, -, hsh, -⟩ := d_eval_ptr (M₀ := M₀) F.ht F.hacc F.hN hmd hsd hsd16 hrow_lt hcol1_lt layout hlay
           rw [ho, Option.some.injEq] at hv; subst hv
           change ViewElem.indicesAt { view := 0, indices := [.const 0, t47, t40] } env M₀ = some idx at hidx
           simp only [ViewElem.indicesAt, evalInt_const, ht47, ht40, List.mapM_cons, List.mapM_nil,
             Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hidx
           rw [← hidx]; exact hsh)

end EvalHelpers

/-! ## 7. Main Structural Theorems -/

section Main
variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

theorem launch_fits_of_cuda {L : Launch 𝕜}
    (hL : CudaLaunchFits (memSpec (𝕜 := 𝕜)) L) :
    summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L := by
  apply StructuralSummary.launchFits_of_cuda (by rw [summary_ntid]; rfl) ?_ hL
  let p0 : Param := params[0]'(by decide)
  let p1 : Param := params[1]'(by decide)
  have hp0 : p0 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.head _
  have hp1 : p1 ∈ (memSpec (𝕜 := 𝕜)).params := List.Mem.tail _ (List.Mem.head _)
  intro p hp
  rw [summary_params] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨"shape_m", _, 0, .int .w32 false, p1, rfl, hp1, rfl, rfl, rfl, fun _ h => nomatch h⟩
  · exact ⟨"grouped_layout", _, 0, .pointer (.int .w32 true), p0, rfl, hp0, rfl, rfl, rfl, fun _ h => nomatch h⟩

theorem view_forms : HasViewFormsOfLayout (memSpec (𝕜 := 𝕜)) := by
  dsimp only [HasViewFormsOfLayout, memSpec, MemSpec.of]
  intro sz layout hlay
  rcases sz with ⟨t, M, N, K, G, Ks, acc⟩
  cases acc <;> cases t <;>
    dsimp only [sm100_bf16_gemm_impl_spec] at hlay <;>
    cases hlay
  all_goals
    refine ⟨?_, ?_⟩
    · intro view hv
      dsimp only at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      repeat (first | (rcases hv with rfl | hv; · rfl) | (rw [hv]; rfl))
    · intro view hv
      dsimp only at hv
      simp only [List.mem_singleton] at hv
      rw [hv]
      refine ⟨rfl, ?_⟩
      dsimp only [Spec.TensorLayout.withBuffer, Spec.TensorLayout.withTolerance, Spec.TensorLayout.withBox,
        Option.all, Tolerance.MetByEqual, List.all, Tolerance.elementMetByEqual]
      norm_num

theorem cuts_hold :
    ∀ (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : (memSpec (𝕜 := 𝕜)).Sizes)
      (s : (memSpec (𝕜 := 𝕜)).State sz) (i : (memSpec (𝕜 := 𝕜)).In sz) (cuts : CutVal),
      summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L → TmaMapsFit L → MemIntFits M₀ → (memSpec (𝕜 := 𝕜)).pre L M₀ →
      (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) (memSpec (𝕜 := 𝕜)).params (memSpec (𝕜 := 𝕜)).binding L).pre s i M₀ →
      summary.CutValSatisfies L M₀ cuts → ∀ cl ∈ summary.cutLines, summary.CutLineHoldsAt L M₀ cuts cl := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ cl hcl; cases hcl

theorem writes_land : summary.NestedBoxWritesLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre _
  exact writes_land_all (extract_preFacts hL hT hM hSp hpre)

theorem read_events_land : summary.NestedBoxReadEventsLand (memSpec (𝕜 := 𝕜)) := by
  intro L M₀ sz s i cuts hL hT hM hSp hpre _ r hr
  have F := extract_preFacts hL hT hM hSp hpre
  dsimp [summary] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact read_gl_lands F
  · exact read_gl_lands F
  · exact read_gl_lands F
  · exact read_gl_lands F
  · exact read_gl_lands F
  · exact read_gl_lands F
  · exact read_gl_lands F
  · exact read_gl_lands F
  · exact read_a_lands F 0 (by decide)
  · exact read_b_lands F 0 (by decide)
  · exact read_a_lands F 1 (by decide)
  · exact read_b_lands F 1 (by decide)
  · exact read_a_lands F 2 (by decide)
  · exact read_b_lands F 2 (by decide)
  · exact read_a_lands F 3 (by decide)
  · exact read_b_lands F 3 (by decide)
  · exact read_a_lands F 4 (by decide)
  · exact read_b_lands F 4 (by decide)
  · exact read_a_lands F 5 (by decide)
  · exact read_b_lands F 5 (by decide)
  · exact read_a_lands F 6 (by decide)
  · exact read_b_lands F 6 (by decide)
  · exact read_a_lands F 7 (by decide)
  · exact read_b_lands F 7 (by decide)

theorem output_places : summary.NestedBoxOutputPlaces (memSpec (𝕜 := 𝕜)) :=
  summary.nestedBoxOutputPlaces_of_noPadding (memSpec (𝕜 := 𝕜)) fun w hw L M₀ sz s i cuts hL hT hM hSp hpre _ layout hlay o ho cid t outers iter box hg hout hit hbox hgd idx hidx =>
    ⟨0, by dsimp [summary] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> decide,
      by rw [bumpLast_zero_local]; exact write_in_shape_of_guard hL hT hM hSp hpre hw hlay ho hg hout hit hbox hgd hidx⟩

theorem one_writer : summary.NestedBoxOneWriter (memSpec (𝕜 := 𝕜)) :=
  summary.nestedBoxOneWriter_of_span_one_noPadding (memSpec (𝕜 := 𝕜))
    (fun w hw => by dsimp [summary] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> rfl)
    (fun w₁ hw₁ w₂ hw₂ _ => by
      dsimp [summary] at hw₁ hw₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₁ hw₂
      rcases hw₁ with rfl | rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl | rfl <;> rfl)
    (fun w hw L M₀ sz s i cuts hL hT hM hSp hpre _ layout hlay o ho cid t outers iter box hg hout hit hbox hgd idx hidx =>
      write_in_shape_of_guard hL hT hM hSp hpre hw hlay ho hg hout hit hbox hgd hidx)

theorem elements_written : summary.NestedWriteBoxElementsWritten (memSpec (𝕜 := 𝕜)) := by
  dsimp only [StructuralSummary.NestedWriteBoxElementsWritten, StructuralSummary.NestedWriteBoxElementsWrittenOn,
    memSpec, MemSpec.of]
  intro k _ L M₀ sz s i cuts hL hT hM hSp hpre _ layout hlay view hview idx
  have F := extract_preFacts hL hT hM hSp hpre
  rcases sz with ⟨t', M, N, K, G, Ks, acc'⟩
  have ht := F.ht; have hacc := F.hacc; have hN := F.hN
  dsimp only at ht hacc hN ⊢; subst ht; subst hacc
  dsimp only [sm100_bf16_gemm_impl_spec] at hlay
  injection hlay with hlay_eq; subst hlay_eq
  cases k with
  | succ k' => simp at hview
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hview; subst hview
    rcases idx with ⟨eg, em, en, ⟨⟩⟩
    have heg : eg.val = 0 := by have := eg.isLt; dsimp [GemmType.dGroups] at this; omega
    have hm_lt : em.val < M := em.isLt
    have hn_lt : en.val < 4096 := by have := en.isLt; omega
    have hM_pos : 0 < M := by omega
    have hM_lt := F.hM_lt
    set mBlk : Nat := (M + 255) / 256
    set mTile : Nat := em.val / 256
    set nBlk : Nat := en.val / 128
    set mGroup : Nat := mTile / 8
    set mBase : Nat := mGroup * 8
    set gSize : Nat := min (mBlk - mBase) 8
    set mOff : Nat := mTile % 8
    have hmTile_lt : mTile < mBlk := by dsimp [mTile, mBlk]; omega
    have hnBlk_lt : nBlk < 32 := by dsimp [nBlk]; omega
    have hmBase_lt : mBase < mBlk := by dsimp [mBase, mGroup]; omega
    have hgSize_lo : 1 ≤ gSize := by dsimp [gSize]; omega
    have hgSize_hi : gSize ≤ 8 := Nat.min_le_right _ _
    have hmOff_lt : mOff < gSize := by dsimp [mOff, gSize, mBase, mGroup]; omega
    have hinGrp_lt : nBlk * gSize + mOff < 256 := by
      have : nBlk * gSize ≤ 31 * 8 := Nat.mul_le_mul (by omega) hgSize_hi
      omega
    set bIdx : Nat := mGroup * 256 + nBlk * gSize + mOff
    have hbIdx_lt : bIdx < mBlk * 32 := by
      dsimp only [bIdx, gSize]
      by_cases hle : mBlk - mBase ≤ 8
      · rw [Nat.min_eq_left hle]
        have hmOff_lt' : mOff < mBlk - mBase := by dsimp [gSize] at hmOff_lt; omega
        have h1 : nBlk * (mBlk - mBase) + mOff < 32 * (mBlk - mBase) := by nlinarith
        have h2 : mGroup * 256 = mBase * 32 := by dsimp [mBase]; omega
        have h3 : mBase * 32 + 32 * (mBlk - mBase) = mBlk * 32 := by
          rw [Nat.mul_comm 32 (mBlk - mBase), ← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hmBase_lt)]
        omega
      · rw [Nat.min_eq_right (by omega)]
        have : mBase + 8 ≤ mBlk := by omega
        dsimp [mBase] at this; omega
    set cx : Nat := bIdx % 148
    set iter0 : Nat := bIdx / 148
    set iter1 : Nat := (em.val % 256) / 32
    set box : Nat := (em.val % 16) * 64 + (en.val % 64)
    have hcx_lt : cx < 148 := Nat.mod_lt _ (by decide)
    have hcx_nb : cx < mBlk * 32 := by
      have : cx ≤ bIdx := Nat.mod_le bIdx 148; omega
    have hbIdx_eq : cx + iter0 * 148 = bIdx := by
      dsimp [cx, iter0]; have := Nat.div_add_mod bIdx 148; omega
    have hiter0_lt : iter0 < (mBlk * 32 - cx - 1) / 148 + 1 := by
      have h1 : iter0 * 148 ≤ mBlk * 32 - cx - 1 := by omega
      have h2 : iter0 ≤ (mBlk * 32 - cx - 1) / 148 := (Nat.le_div_iff_mul_le (by decide)).mpr h1
      omega
    have hiter1_lt : iter1 < 8 := by dsimp [iter1]; omega
    have hbox_lt : box < 1024 := by dsimp [box]; omega
    have hgrid : InGrid L summary.ntid ⟨cx, 0, 0⟩ 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [F.hgx]; exact hcx_lt
      · rw [F.hgy]; exact Nat.zero_lt_one
      · rw [F.hgz]; exact Nat.zero_lt_one
      · rw [summary_ntid]; decide
    have hbase_hpM : cutThreadEnv cuts L ⟨cx, 0, 0⟩ 0 (.param 8 .w32) = some (.int (M : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv, F.hload8]
    have hbase_hcx : cutThreadEnv cuts L ⟨cx, 0, 0⟩ 0 (.sreg .ctaidX) = some (.int (cx : ℤ)) := by
      simp [cutThreadEnv, withCutVal, threadEnv]
    obtain ⟨_, _, _, _, htrips_base⟩ := eval_outer_loop F hcx_lt hbase_hpM hbase_hcx
    have hout : LoopSummary.InOuterLoops writeLoop (cutThreadEnv cuts L ⟨cx, 0, 0⟩ 0) M₀ [iter0] := by
      refine ⟨⟨(((mBlk * 32 - cx - 1) / 148 + 1 : ℕ) : ℤ), htrips_base hcx_nb, by exact_mod_cast hiter0_lt⟩, rfl⟩
    have hit1 : LoopSummary.InIteration writeLoop (LoopSummary.bindOuters (cutThreadEnv cuts L ⟨cx, 0, 0⟩ 0) [iter0] 0) M₀ iter1 := by
      refine ⟨8, by simp [evalInt, SymTerm.evalVal, writeLoop], by exact_mod_cast hiter1_lt⟩
    set env := cutNestedIterBoxEnv cuts L ⟨cx, 0, 0⟩ 0 writeLoop [iter0] iter1 (some 1024) box
    have hpM : env (.param 8 .w32) = some (.int (M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, F.hload8]
    have hcx_env : env (.sreg .ctaidX) = some (.int (cx : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv]
    have hit0_env : env (.iter 0) = some (.int (iter0 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
    have hit1_env : env (.iter 1) = some (.int (iter1 : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop]
    have hbox_env : env .boxElem = some (.int (box : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt]
    obtain ⟨_, _, ht2_env, _, _⟩ := eval_outer_loop F hcx_lt hpM hcx_env
    have ht2_one : evalInt env M₀ t2 = some 1 := by
      rw [ht2_env]; simp [show cx < ((M + 255) / 256) * 32 from hcx_nb]
    obtain ⟨_, _, ⟨md, hmd, _, hmd_dims, _, hmd_base_lt, sd, hsd, hsd16, hsd_lt⟩, _⟩ := F.hmaps_of_pos hM_pos
    have hmd_base : env (.tmapBase 320) = some (.int (md.base : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd]
    have hmd_str : env (.tmapStride 320 1) = some (.int (sd : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hsd]
    have hmd_d0 : env (.tmapDim 320 0) = some (.int 4096) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    have hmd_d1 : env (.tmapDim 320 1) = some (.int (M : ℤ)) := by
      simp [env, cutNestedIterBoxEnv, boxEnvAt, LoopSummary.envAt, LoopSummary.bindOuters, writeLoop, cutThreadEnv, withCutVal, threadEnv, hmd, hmd_dims]
    obtain ⟨_, _, ht12, ht39, ht19, ht46, ht20, ht40, ht22, ht47, _, _, _, _⟩ :=
      eval_write_common F hcx_lt hcx_nb hiter0_lt hiter1_lt hbox_lt hpM hcx_env hit0_env hit1_env hbox_env
        hmd_base hmd_str hmd_d0 hmd_d1 hmd_base_lt hsd16 hsd_lt
    have hb_div256 : bIdx / 256 = mGroup := by
      dsimp only [bIdx]; omega
    have hb_mod256 : bIdx % 256 = nBlk * gSize + mOff := by
      dsimp only [bIdx]; omega
    have hmBase_rec : ((cx + iter0 * 148) / 256) * 8 = mBase := by rw [hbIdx_eq, hb_div256]
    have hnBlk_rec : ((cx + iter0 * 148) % 256) / min (mBlk - ((cx + iter0 * 148) / 256) * 8) 8 = nBlk := by
      rw [hmBase_rec, hbIdx_eq, hb_mod256]
      change (nBlk * gSize + mOff) / gSize = nBlk
      rw [Nat.mul_comm nBlk gSize, Nat.mul_add_div hgSize_lo, Nat.div_eq_of_lt hmOff_lt]; omega
    have hmOff_rec : ((cx + iter0 * 148) % 256) % min (mBlk - ((cx + iter0 * 148) / 256) * 8) 8 = mOff := by
      rw [hmBase_rec, hbIdx_eq, hb_mod256]
      change (nBlk * gSize + mOff) % gSize = mOff
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmOff_lt]
    have hmSum_rec : (((cx + iter0 * 148) / 256) * 8 + ((cx + iter0 * 148) % 256) % min (mBlk - ((cx + iter0 * 148) / 256) * 8) 8) = mTile := by
      rw [hmOff_rec, hmBase_rec]; dsimp [mBase, mGroup, mOff]; omega
    have hbox_mod64 : box % 64 = en.val % 64 := by dsimp [box]; omega
    have hbox_div64 : (box / 64) % 16 = em.val % 16 := by dsimp [box]; omega
    have hrow0_eq : (((cx + iter0 * 148) / 256) * 8 + ((cx + iter0 * 148) % 256) % min (mBlk - ((cx + iter0 * 148) / 256) * 8) 8) * 256 +
        iter1 * 32 + (box / 64) % 16 = mTile * 256 + iter1 * 32 + em.val % 16 := by
      rw [hmSum_rec, hbox_div64]
    have hrow1_eq : (((cx + iter0 * 148) / 256) * 8 + ((cx + iter0 * 148) % 256) % min (mBlk - ((cx + iter0 * 148) / 256) * 8) 8) * 256 +
        iter1 * 32 + 16 + (box / 64) % 16 = mTile * 256 + iter1 * 32 + 16 + em.val % 16 := by
      rw [hmSum_rec, hbox_div64]
    have hcol0_eq : (((cx + iter0 * 148) % 256) / min (mBlk - ((cx + iter0 * 148) / 256) * 8) 8) * 128 + box % 64 =
        nBlk * 128 + en.val % 64 := by rw [hnBlk_rec, hbox_mod64]
    have hcol1_eq : (((cx + iter0 * 148) % 256) / min (mBlk - ((cx + iter0 * 148) / 256) * 8) 8) * 128 + 64 + box % 64 =
        nBlk * 128 + 64 + en.val % 64 := by rw [hnBlk_rec, hbox_mod64]
    by_cases hrow_hi : em.val % 32 < 16
    · have hem_eq : mTile * 256 + iter1 * 32 + em.val % 16 = em.val := by dsimp [mTile, iter1]; omega
      rw [hrow0_eq, hem_eq] at ht19 ht22
      have ht19_one : evalInt env M₀ t19 = some 1 := by rw [ht19]; simp [hm_lt]
      by_cases hcol_hi : en.val % 128 < 64
      · have hen_eq : nBlk * 128 + en.val % 64 = en.val := by dsimp [nBlk]; omega
        rw [hcol0_eq, hen_eq] at ht20
        refine ⟨summary.writes[0], List.getElem_mem (by decide), rfl, ⟨cx, 0, 0⟩, 0, [iter0], iter1, box,
          hgrid, hout, hit1, hbox_lt, ?_, ?_, ?_⟩
        · have h12 : evalInt env M₀ (.app2 (.pbin .and) t12 t19) = some 1 := by rw [evalInt_pbin_and ht12 ht19_one]; rfl
          have hg_e : evalInt env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t12 t19)) = some 1 := by
            rw [evalInt_pbin_and ht2_one h12]; rfl
          exact evalVal_of_evalInt hg_e
        · simp [runPos, summary]
        · change Option.map (fun x => bumpLast x (runPos _ 1))
            (ViewElem.indicesAt { view := 0, indices := [.const 0, t22, t20] } env M₀) = _
          simp [ViewElem.indicesAt, evalInt_const, ht22, ht20, runPos, bumpLast_zero_local]
          change [(0 : ℤ), (em.val : ℤ), (en.val : ℤ)] = [(eg.val : ℤ), (em.val : ℤ), (en.val : ℤ)]
          rw [heg]; rfl
      · have hen_eq : nBlk * 128 + 64 + en.val % 64 = en.val := by dsimp [nBlk]; omega
        rw [hcol1_eq, hen_eq] at ht40
        refine ⟨summary.writes[1], List.getElem_mem (by decide), rfl, ⟨cx, 0, 0⟩, 0, [iter0], iter1, box,
          hgrid, hout, hit1, hbox_lt, ?_, ?_, ?_⟩
        · have h12 : evalInt env M₀ (.app2 (.pbin .and) t39 t19) = some 1 := by rw [evalInt_pbin_and ht39 ht19_one]; rfl
          have hg_e : evalInt env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t39 t19)) = some 1 := by
            rw [evalInt_pbin_and ht2_one h12]; rfl
          exact evalVal_of_evalInt hg_e
        · simp [runPos, summary]
        · change Option.map (fun x => bumpLast x (runPos _ 1))
            (ViewElem.indicesAt { view := 0, indices := [.const 0, t22, t40] } env M₀) = _
          simp [ViewElem.indicesAt, evalInt_const, ht22, ht40, runPos, bumpLast_zero_local]
          change [(0 : ℤ), (em.val : ℤ), (en.val : ℤ)] = [(eg.val : ℤ), (em.val : ℤ), (en.val : ℤ)]
          rw [heg]; rfl
    · have hem_eq : mTile * 256 + iter1 * 32 + 16 + em.val % 16 = em.val := by dsimp [mTile, iter1]; omega
      rw [hrow1_eq, hem_eq] at ht46 ht47
      have ht46_one : evalInt env M₀ t46 = some 1 := by rw [ht46]; simp [hm_lt]
      by_cases hcol_hi : en.val % 128 < 64
      · have hen_eq : nBlk * 128 + en.val % 64 = en.val := by dsimp [nBlk]; omega
        rw [hcol0_eq, hen_eq] at ht20
        refine ⟨summary.writes[2], List.getElem_mem (by decide), rfl, ⟨cx, 0, 0⟩, 0, [iter0], iter1, box,
          hgrid, hout, hit1, hbox_lt, ?_, ?_, ?_⟩
        · have h12 : evalInt env M₀ (.app2 (.pbin .and) t12 t46) = some 1 := by rw [evalInt_pbin_and ht12 ht46_one]; rfl
          have hg_e : evalInt env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t12 t46)) = some 1 := by
            rw [evalInt_pbin_and ht2_one h12]; rfl
          exact evalVal_of_evalInt hg_e
        · simp [runPos, summary]
        · change Option.map (fun x => bumpLast x (runPos _ 1))
            (ViewElem.indicesAt { view := 0, indices := [.const 0, t47, t20] } env M₀) = _
          simp [ViewElem.indicesAt, evalInt_const, ht47, ht20, runPos, bumpLast_zero_local]
          change [(0 : ℤ), (em.val : ℤ), (en.val : ℤ)] = [(eg.val : ℤ), (em.val : ℤ), (en.val : ℤ)]
          rw [heg]; rfl
      · have hen_eq : nBlk * 128 + 64 + en.val % 64 = en.val := by dsimp [nBlk]; omega
        rw [hcol1_eq, hen_eq] at ht40
        refine ⟨summary.writes[3], List.getElem_mem (by decide), rfl, ⟨cx, 0, 0⟩, 0, [iter0], iter1, box,
          hgrid, hout, hit1, hbox_lt, ?_, ?_, ?_⟩
        · have h12 : evalInt env M₀ (.app2 (.pbin .and) t39 t46) = some 1 := by rw [evalInt_pbin_and ht39 ht46_one]; rfl
          have hg_e : evalInt env M₀ (.app2 (.pbin .and) t2 (.app2 (.pbin .and) t39 t46)) = some 1 := by
            rw [evalInt_pbin_and ht2_one h12]; rfl
          exact evalVal_of_evalInt hg_e
        · simp [runPos, summary]
        · change Option.map (fun x => bumpLast x (runPos _ 1))
            (ViewElem.indicesAt { view := 0, indices := [.const 0, t47, t40] } env M₀) = _
          simp [ViewElem.indicesAt, evalInt_const, ht47, ht40, runPos, bumpLast_zero_local]
          change [(0 : ℤ), (em.val : ℤ), (en.val : ℤ)] = [(eg.val : ℤ), (em.val : ℤ), (en.val : ℤ)]
          rw [heg]; rfl

theorem all_structural : summary.NestedWriteBoxAllStructural (memSpec (𝕜 := 𝕜)) where
  view_forms := view_forms
  output_places := output_places
  cuts_hold := cuts_hold
  writes_land := writes_land
  read_events_land := read_events_land
  one_writer := one_writer
  elements_written := elements_written

end Main

#print axioms launch_fits_of_cuda
#print axioms view_forms
#print axioms output_places
#print axioms cuts_hold
#print axioms writes_land
#print axioms read_events_land
#print axioms one_writer
#print axioms elements_written
#print axioms all_structural

end DeepGEMM.sm100_bf16_gemm_impl.sm100_6ffe46a79e.Structural
