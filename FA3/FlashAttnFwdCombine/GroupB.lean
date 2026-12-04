import FA3.FlashAttnFwdCombine.GroupA

/-! Parameterized `ProofCore`-only Structural proof library for all 3 Group B non-varlen
`FlashAttnFwdCombine` instantiations (`BM=16`, `BK=64`, `kLogMaxSplits=8`, `lseR=16`, `oFmt ∈ {fp32, bf16, fp16}`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace FA_3.FlashAttnFwdCombine.GroupB

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open CUDA.flash_attention_3.src.hopper.flash_fwd_combine_kernel
  (FlashAttnFwdCombine_spec FlashAttnFwdCombine_In FlashAttnFwdCombine_State)
open FA_3.FlashAttnFwdCombine.Common FA_3.FlashAttnFwdCombine.NonVarlen
open FA_3.FlashAttnFwdCombine.NonVarlenDriver FA_3.FlashAttnFwdCombine.GroupA

section CanonicalTerms

def gb_t0 : SymTerm :=
  .app2 (.ibin .add ⟨.u, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidY)) (.const 2147483648))
    (.var (.sreg .ctaidX))

def gb_t1 : SymTerm :=
  .app2 (.ibin .add ⟨.u, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.u, .w64⟩) (.var (.sreg .ctaidZ)) (.const 140737488355328))
    gb_t0

def gb_t2 : SymTerm := .app2 (.cutValue 28 .w32) gb_t1 (.const 0)
def gb_t3 : SymTerm := .app2 (.setp .ge ⟨.s, .w32⟩) gb_t2 (.var (.param 0 .w32))
def gb_t4 : SymTerm := .app1 .pnot gb_t3
def gb_t5 : SymTerm := .app2 (.cutValue 46 .w32) gb_t1 (.const 0)
def gb_t6 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.param 88 .w32)) (.var (.param 80 .w32))
def gb_t7 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) gb_t6 (.const 15)
def gb_t8 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) gb_t7
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) gb_t7 (.const 31)) (.const 28))
def gb_t9 : SymTerm :=
  .app2 (.pbin .and) gb_t4 (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t5 (.app2 (.shr ⟨.s, .w32⟩) gb_t8 (.const 4))))
def gb_t10 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 216 .w64)) (.const 0)
def gb_t11 : SymTerm := .app2 (.mulWide ⟨.s, .w32⟩) gb_t2 (.const 4)
def gb_t12 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64)) gb_t11
def gb_t13 : SymTerm := .app3 .selp gb_t10 (.var (.param 84 .w32)) (.app1 (.initCell .w32) gb_t12)
def gb_t14 : SymTerm :=
  .app2 (.pbin .and) gb_t9 (.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t13 (.const 2)))
def gb_t15 : SymTerm :=
  .app2 (.pbin .and) gb_t14 (.app1 .pnot (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidY)) (.const 0)))
def gb_t16 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.var .tid)
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) (.var .tid) (.const 31)) (.const 28))
def gb_t17 : SymTerm :=
  .app2 (.ibin .sub ⟨.s, .w32⟩) (.var .tid) (.app2 (.ibin .and ⟨.b, .w32⟩) gb_t16 (.const 4294967280))
def gb_t18 : SymTerm := .app2 (.setp .ne ⟨.s, .w32⟩) gb_t17 (.const 0)
def gb_t19 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidX)) (.const 4)
def gb_t20 : SymTerm := .app2 (.shr ⟨.s, .w32⟩) gb_t16 (.const 4)
def gb_t21 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) gb_t19 gb_t20
def gb_t22 : SymTerm :=
  .app2 (.pbin .and) gb_t15 (.app1 .pnot (.app2 (.pbin .or) gb_t18 (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t21 gb_t6)))
def gb_t23 : SymTerm := .app2 (.cutValue 676 .w32) gb_t1 (.var .tid)
def gb_t24 : SymTerm := .app2 (.setp .eq ⟨.s, .w64⟩) (.var (.param 224 .w64)) (.const 0)
def gb_t25 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 224 .w64)) gb_t11
def gb_t26 : SymTerm :=
  .app1 (.cvt true .w32 true .w64 .w64) (.app3 .selp gb_t24 gb_t2 (.app1 (.initCell .w32) gb_t25))
def gb_t27 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 160 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) gb_t23))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 168 .w64)) gb_t26)
def gb_t28 : SymTerm := .app2 (.cutValue 675 .w32) gb_t1 (.var .tid)
def gb_t29 : SymTerm :=
  .app2 (.shl ⟨.b, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩) gb_t27 (.app1 (.cvt true .w32 true .w64 .w64) gb_t28)) (.const 2)
def gb_t30 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidZ))
def gb_t31 : SymTerm := .app2 (.ibin .div ⟨.s, .w32⟩) (.var .tid) (.const 16)
def gb_t32 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) gb_t19 gb_t31
def gb_t33 : SymTerm :=
  .app3 .selp
    (.app2 (.setp .eq ⟨.u, .w64⟩) (.app2 (.zcmp .le) (.const 2147483648) gb_t32) (.const 1))
    (.app2 (.zbin .sub .int) gb_t32 (.const 4294967296)) gb_t32
def gb_t34 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) (.var (.param 176 .w32))
def gb_t35 : SymTerm := .app2 (.zbin .ediv .int) gb_t33 gb_t34
def gb_t36 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) gb_t35
def gb_t37 : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .emod .int) gb_t33 gb_t34)
def gb_t38 : SymTerm :=
  .app2 (.ibin .div ⟨.u, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 0)) (.const 4)) (.const 4)
def gb_t39 : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 176 .w32)) (.var (.outIndex 1))) (.const 4)
def gb_t40 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 2)) (.const 4)) gb_t39
def gb_t41 : SymTerm := .app2 (.ibin .rem ⟨.u, .w64⟩) gb_t40 (.const 64)
def gb_t42 : SymTerm :=
  .app2 (.shl ⟨.u, .w64⟩)
    (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) gb_t41 (.const 2)) (.const 15)) (.const 4)
def gb_t43 : SymTerm :=
  .app2 (.ibin .or ⟨.u, .w64⟩) (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0) gb_t42) (.const 0)
def gb_t47 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) gb_t5 (.const 4)
def gb_t48 : SymTerm :=
  .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) gb_t21) (.app2 (.zbin .sub .int) gb_t21 (.const 4294967296)) gb_t21
def gb_t49 : SymTerm := .app2 (.zbin .ediv .int) gb_t48 gb_t34
def gb_t50 : SymTerm :=
  .app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_t47 gb_t20) gb_t6) gb_t49 (.const 4294967295)
def gb_t51 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) gb_t17 (.const 2)
def gb_t52 : SymTerm := .app2 (.shl ⟨.b, .w32⟩) (.var (.sreg .ctaidY)) (.const 6)
def gb_t53 : SymTerm :=
  .app2 (.pbin .or)
    (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t50 (.const 0))
    (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t51 (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) gb_t52))
def gb_t54 : SymTerm := .app1 .pnot gb_t53
def gb_t55 : SymTerm := .app2 (.pbin .and) gb_t14 gb_t54
def gb_t56 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) gb_t51
def gb_t57 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) gb_t52
def gb_t58 : SymTerm := .app2 (.zbin .emod .int) gb_t48 gb_t34
def gb_t59 : SymTerm := .app1 (.cvt true .w32 true .w64 .w64) gb_t58
def gb_t60 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) gb_t56 gb_t57)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 128 .w64)) gb_t59)
def gb_t61 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) gb_t60
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 136 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) gb_t50))
def gb_t62 (sh : ℤ) : SymTerm :=
  .app2 (.shl ⟨.b, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩) gb_t61 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 144 .w64)) gb_t26))
    (.const sh)
def gb_t63 (sh : ℤ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 120 .w64)) (gb_t62 sh)
def gb_t64 : SymTerm :=
  .app1 (.cvt true .w32 false .w64 .w64)
    (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t32 gb_t6) gb_t35 (.const 4294967295))
def gb_t65 : SymTerm := .app2 (.ibin .rem ⟨.s, .w32⟩) (.var .tid) (.const 16)
def gb_t66 : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) gb_t65) (.const 4)
def gb_t67 : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.sreg .ctaidY))) (.const 64)
def gb_t68 : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) gb_t66 gb_t67
def gb_dIdx (k : ℕ) : SymTerm :=
  if k = 0 then gb_t68 else .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (k : ℤ)) gb_t66) gb_t67

def gb_lse_g : SymTerm :=
  .app2 (.pbin .and) gb_t14 (.app1 .pnot (.app2 (.setp .ge ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_t47 gb_t17) gb_t6))
def gb_lse_row : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) gb_t19 gb_t17
def gb_lse_rowS : SymTerm :=
  .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) gb_lse_row) (.app2 (.zbin .sub .int) gb_lse_row (.const 4294967296)) gb_lse_row
def gb_lse_h : SymTerm := .app2 (.zbin .ediv .int) gb_lse_rowS gb_t34
def gb_lse_bterm : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 112 .w64)) gb_t26
def gb_lse_hb : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 104 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) gb_lse_h))
    gb_lse_bterm
def gb_lse_i : SymTerm := .app2 (.zbin .emod .int) gb_lse_rowS gb_t34
def gb_lse_base : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) gb_lse_hb (.app1 (.cvt true .w32 true .w64 .w64) gb_lse_i)
def gb_lse_sIdx : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) gb_t31
def gb_lse_irow : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) gb_t19 gb_t65
def gb_lse_irowS : SymTerm :=
  .app3 .selp
    (.app2 (.setp .eq ⟨.u, .w64⟩) (.app2 (.zcmp .le) (.const 2147483648) gb_lse_irow) (.const 1))
    (.app2 (.zbin .sub .int) gb_lse_irow (.const 4294967296)) gb_lse_irow
def gb_lse_ih : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .ediv .int) gb_lse_irowS gb_t34)
def gb_lse_ii : SymTerm := .app1 (.cvt true .w32 false .w64 .w64) (.app2 (.zbin .emod .int) gb_lse_irowS gb_t34)
def gb_lse_split (k16 : ℕ) : SymTerm :=
  if k16 = 0 then gb_t20 else .app2 (.ibin .add ⟨.s, .w32⟩) gb_t20 (.const (k16 : ℤ))
def gb_lse_addrIdx (k16 : ℕ) : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) gb_lse_base
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 96 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) (gb_lse_split k16)))

def gb_oa_t150 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 64 .w64)) gb_t26) gb_t57)
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 56 .w64)) (.app1 (.cvt true .w32 true .w64 .w64) gb_t49))
def gb_oa_base : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩) gb_oa_t150 (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 40 .w64)) gb_t59))
    gb_t56
def gb_oa_s1 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64))
    (.app2 (.shl ⟨.b, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) gb_oa_base (.var (.param 48 .w64))) (.const 2))
def gb_oa_s2_off : SymTerm :=
  .app2 (.shl ⟨.b, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩) gb_oa_base (.app2 (.shl ⟨.b, .w64⟩) (.var (.param 48 .w64)) (.const 1))) (.const 2)

def gb_mvi : SymTerm := .app2 (.cutValue 687 .w32) gb_t1 (.var .tid)
def gb_mvi_ge0 : SymTerm :=
  .app2 (.pbin .and) gb_t14 (.app1 .pnot (.app2 (.setp .lt ⟨.s, .w32⟩) gb_mvi (.const 0)))
def gb_mvi_lt3 : SymTerm := .app2 (.setp .lt ⟨.u, .w32⟩) gb_mvi (.const 3)
def gb_main_entry : SymTerm := .app2 (.pbin .and) gb_mvi_ge0 (.app1 .pnot gb_mvi_lt3)
def gb_iter4 : SymTerm := .app2 (.ibin .mulLo ⟨.s, .w32⟩) (.var (.iter 0)) (.const 4)
def gb_mvi_p1 : SymTerm := .app2 (.ibin .add ⟨.s, .w32⟩) gb_mvi (.const 1)
def gb_mvi_rem4 : SymTerm := .app2 (.ibin .and ⟨.b, .w32⟩) gb_mvi_p1 (.const 3)
def gb_main_n : SymTerm :=
  .app1 (.cvt true .w32 false .w64 .w64)
    (.app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.s, .w32⟩) gb_mvi_p1 gb_mvi_rem4) (.const 4294967292))
def gb_main_q : SymTerm := .app2 (.ibin .div ⟨.s, .w64⟩) gb_main_n (.const 4)
def gb_main_trips : SymTerm := .app2 (.ibin .add ⟨.s, .w64⟩) gb_main_q (.const 1)
def gb_main_th : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w64⟩) gb_main_n (.const 0))
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) gb_main_n (.const 4)) (.const 0)))
    (.app2 (.setp .ge ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) gb_main_n (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-4)) gb_main_q))
      (.const (-2147483648)))
def gb_iter4_64 : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app1 (.cvt true .w32 false .w64 .w64) (.var (.iter 0))) (.const 4)
def gb_main_loop : LoopSummary :=
  { depth := 0, trips := gb_main_trips, tripsHold := gb_main_th, site := 711, entry := gb_main_entry }

def gb_rem_entry : SymTerm :=
  .app2 (.pbin .and) gb_mvi_ge0 (.app1 .pnot (.app2 (.setp .eq ⟨.s, .w32⟩) gb_mvi_rem4 (.const 0)))
def gb_rem_base4 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.ibin .mulLo ⟨.s, .w32⟩) (.app2 (.ibin .sub ⟨.b, .w64⟩) gb_main_trips (.const 1)) (.const 4)) (.const 4)
def gb_rem_s : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app1 (.cvt true .w32 true .w64 .w64)
      (.app2 (.ibin .add ⟨.s, .w32⟩) (.app3 .selp gb_mvi_lt3 (.const 0) gb_rem_base4) (.const 3)))
    (.var (.iter 0))
def gb_rem_guard : SymTerm :=
  .app2 (.pbin .and) gb_rem_entry
    (.app2 (.pbin .and)
      (.app1 .pnot (.app2 (.setp .gt ⟨.s, .w32⟩) (.app1 (.cvt false .w64 false .w32 .w32) gb_rem_s) gb_mvi))
      gb_t54)
def gb_rem_addr_off : SymTerm :=
  .app2 (.shl ⟨.b, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩) gb_oa_base (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 48 .w64)) gb_rem_s))
    (.const 2)
def gb_rem_n : SymTerm :=
  .app1 (.cvt true .w32 false .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_mvi_rem4 (.const 4294967295))
def gb_rem_th : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (.app2 (.setp .ge ⟨.s, .w64⟩) gb_rem_n (.const 0))
      (.app2 (.setp .eq ⟨.s, .w64⟩) (.app2 (.ibin .rem ⟨.s, .w64⟩) gb_rem_n (.const 1)) (.const 0)))
    (.app2 (.setp .ge ⟨.s, .w64⟩)
      (.app2 (.ibin .add ⟨.s, .w64⟩) gb_rem_n (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.const (-1)) gb_rem_n))
      (.const (-2147483648)))
def gb_rem_s4 : SymTerm :=
  .app2 (.ibin .mulLo ⟨.s, .w64⟩)
    (.app3 .selp gb_mvi_lt3 (.const 0) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) gb_main_q)) (.const 4)
def gb_rem_loop : LoopSummary :=
  { depth := 0, trips := .app2 (.ibin .add ⟨.s, .w64⟩) gb_rem_n (.const 1), tripsHold := gb_rem_th, site := 885, entry := gb_rem_entry }

def gb_swiz16_addr0 : SymTerm :=
  let t191 := SymTerm.app2 (.ibin .and ⟨.b, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) gb_t17 (.const 4)) (.const 240)
  let t192 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩)
    (.app2 (.ibin .or ⟨.b, .w32⟩) t191 (.app2 (.ibin .and ⟨.b, .w32⟩) gb_t20 (.const 15)))
    (.app2 (.shr ⟨.u, .w32⟩) t191 (.const 4))
  .app2 (.shl ⟨.b, .w32⟩) t192 (.const 2)

def gb_signed32 (x : SymTerm) : SymTerm :=
  .app3 .selp (.app2 (.zcmp .le) (.const 2147483648) x) (.app2 (.zbin .sub .int) x (.const 4294967296)) x

def gb_ns_raw : SymTerm :=
  .app3 .selp gb_t10 (.var (.param 84 .w32))
    (.app1 (.initCell .w32)
      (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 216 .w64))
        (.app2 (.mulWide ⟨.s, .w32⟩) (.var (.sreg .ctaidZ)) (.const 4))))

def gb_ns_s : SymTerm := gb_signed32 gb_ns_raw

def gb_row_in_500 : SymTerm :=
  .app2 (.zcmp .lt)
    (.app2 (.zbin .add .int)
      (.app2 (.zbin .mul .int) (gb_signed32 (.var (.sreg .ctaidX))) (.const 16))
      (.app2 (.zbin .ediv .int) (.var .tid) (.const 16)))
    (gb_signed32 gb_t6)

def gb_mvi_pred500 (x : SymTerm) : SymTerm :=
  let sx := gb_signed32 x
  .app2 (.pbin .and)
    (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) sx) (.app2 (.zcmp .lt) sx (.const 256)))
    (.app2 (.pbin .or) (.app1 .pnot gb_row_in_500) (.app2 (.zcmp .lt) sx gb_ns_s))

def gb_cut500 : SymTerm := .app2 (.cutValue 500 .w32) gb_t1 (.var .tid)

def gb_wmax16 : SymTerm :=
  let pair (a : SymTerm) : SymTerm :=
    .app2 (.ibin .max ⟨.s, .w32⟩)
      (.app2 (.cutValue 500 .w32) gb_t1 a)
      (.app2 (.cutValue 500 .w32) gb_t1 (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 8)))
  let t4 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const 4)
  let t2 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const 2)
  let t24 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) t2 (.const 4)
  let t1 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const 1)
  let t14 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) t1 (.const 4)
  let t12 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) t1 (.const 2)
  let t124 := SymTerm.app2 (.ibin .xor ⟨.b, .w32⟩) t12 (.const 4)
  let p0 := SymTerm.app2 (.ibin .max ⟨.s, .w32⟩) gb_cut500
    (.app2 (.cutValue 500 .w32) gb_t1 (.app2 (.ibin .xor ⟨.b, .w32⟩) (.var .tid) (.const 8)))
  let l0 := SymTerm.app2 (.ibin .max ⟨.s, .w32⟩)
    (.app2 (.ibin .max ⟨.s, .w32⟩) p0 (pair t4))
    (.app2 (.ibin .max ⟨.s, .w32⟩) (pair t2) (pair t24))
  let l1 := SymTerm.app2 (.ibin .max ⟨.s, .w32⟩)
    (.app2 (.ibin .max ⟨.s, .w32⟩) (pair t1) (pair t14))
    (.app2 (.ibin .max ⟨.s, .w32⟩) (pair t12) (pair t124))
  .app2 (.ibin .max ⟨.s, .w32⟩) l0 l1

def gb_t19435 : SymTerm :=
  .app2 (.zbin .add .int)
    (.app2 (.zbin .mul .int) (.var (.sreg .ctaidX)) (.const 16))
    (.app2 (.zbin .tdiv .int) (.var .tid) (.const 16))
def gb_t19436 : SymTerm := .app2 (.zbin .tmod .int) gb_t19435 gb_t34
def gb_t19437 : SymTerm := .app2 (.zbin .tdiv .int) gb_t19435 gb_t34

def gb_bcast_addr : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) (.app2 (.shl ⟨.b, .w32⟩) gb_t20 (.const 2)) (.const 16384)
def gb_bcast_v : SymTerm := .app2 (.ibin .xor ⟨.u, .w32⟩) gb_bcast_addr (.const 16384)
def gb_bcast_bit (k s : ℤ) : SymTerm :=
  .app2 (.shl ⟨.u, .w32⟩) (.app2 (.ibin .and ⟨.u, .w32⟩) (.app2 (.shr ⟨.u, .w32⟩) gb_bcast_v (.const k)) (.const 1)) (.const s)
def gb_bcast_tL : SymTerm :=
  .app2 (.ibin .xor ⟨.u, .w32⟩)
    (.app2 (.ibin .xor ⟨.u, .w32⟩)
      (.app2 (.ibin .xor ⟨.u, .w32⟩) (gb_bcast_bit 2 4) (gb_bcast_bit 3 5))
      (gb_bcast_bit 4 6))
    (gb_bcast_bit 5 7)
def gb_bcast_tL_adj : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩) gb_bcast_tL
    (.app2 (.shr ⟨.u, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) gb_bcast_tL (.const 31)) (.const 28))
def gb_bcast_tL_ne0 : SymTerm :=
  .app2 (.setp .ne ⟨.s, .w32⟩)
    (.app2 (.ibin .sub ⟨.s, .w32⟩) gb_bcast_tL (.app2 (.ibin .and ⟨.b, .w32⟩) gb_bcast_tL_adj (.const 4294967280)))
    (.const 0)
def gb_bcast_g1 : SymTerm :=
  .app2 (.pbin .and)
    (.app2 (.pbin .and) gb_t14
      (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .gt ⟨.s, .w32⟩) gb_bcast_tL (.const 255)) gb_bcast_tL_ne0)))
    (.app2 (.setp .lt ⟨.u, .w64⟩) gb_bcast_tL (.const 256))
def gb_bcast_a2 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w32⟩)
    (.app2 (.shl ⟨.b, .w32⟩) (.app2 (.shr ⟨.s, .w32⟩) gb_bcast_tL_adj (.const 4)) (.const 2)) (.const 16384)
def gb_bcast_g2 : SymTerm :=
  .app2 (.pbin .and) gb_bcast_g1 (.app2 (.setp .eq ⟨.s, .w64⟩) gb_bcast_a2 gb_bcast_addr)
def gb_bcast_cond : SymTerm :=
  .app2 (.pbin .or) (.app2 (.pbin .and) gb_t14 gb_bcast_g2)
    (.app2 (.pbin .and) (.app2 (.setp .eq ⟨.s, .w64⟩) gb_bcast_tL (.var .tid)) gb_bcast_g2)
def gb_bcast_val : SymTerm :=
  .app3 .selp gb_bcast_cond (.app2 (.cutValue 638 .w32) gb_t1 gb_bcast_tL) (.app1 (.initShared .w32) gb_bcast_addr)

def gb_nlt_row : SymTerm := .app1 .pnot (.app2 (.zcmp .lt) gb_t48 (gb_signed32 gb_t6))

def gb_spec_row_ok : SymTerm :=
  let cz := gb_signed32 (.var (.sreg .ctaidZ))
  .app2 (.pbin .or)
    (.app1 .pnot (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) cz)
      (.app2 (.zcmp .lt) cz (.app1 (.specElem "sz.B" .nat) (.const 0)))))
    (.app2 (.pbin .or) gb_nlt_row
      (.app2 (.zcmp .lt) gb_t48
        (.app2 (.zbin .mul .int)
          (.app1 (.specElem "sz.seqlen_q" .nat) (.app2 .idxCons cz (.const 0)))
          (.app1 (.specElem "sz.H" .nat) (.const 0)))))

def gb_mvi_pred687 (x : SymTerm) : SymTerm :=
  let sx := gb_signed32 x
  let p1 := SymTerm.app2 (.zbin .add .int) sx (.const 1)
  let r4 := SymTerm.app2 (.zbin .emod .int) p1 (.const 4)
  let c1 := SymTerm.app2 (.pbin .and)
    (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) sx) (.app2 (.zcmp .lt) sx (.const 256)))
    (.app2 (.pbin .or) gb_nlt_row (.app2 (.zcmp .lt) sx gb_ns_s))
  let c2 := SymTerm.app2 (.pbin .or) gb_nlt_row (.app2 (.zcmp .le) r4 gb_ns_s)
  let c3 := SymTerm.app2 (.pbin .or) gb_nlt_row
    (.app2 (.zcmp .le)
      (.app2 (.zbin .add .int) (.app2 (.zbin .mul .int) (.const 4) (.app2 (.zbin .ediv .int) p1 (.const 4))) r4)
      gb_ns_s)
  .app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.pbin .and) c1 c2) c3) gb_spec_row_ok

def gb_cf2 : SymTerm := .app2 (.zcmp .eq) gb_t2 (.var (.sreg .ctaidZ))
def gb_cf4 : SymTerm := .app2 (.pbin .or) gb_t3 (.app2 (.zcmp .eq) gb_t5 (.var (.sreg .ctaidX)))
def gb_cf7 : SymTerm := .app2 (.pbin .or) (.app1 .pnot gb_t22) (.app2 (.zcmp .eq) gb_t23 gb_t49)
def gb_cf10 : SymTerm := .app2 (.pbin .or) (.app1 .pnot gb_t22) (.app2 (.zcmp .eq) gb_t28 gb_t58)
def gb_cf11 : SymTerm :=
  .app2 (.pbin .and) (.app2 (.zcmp .le) (.const 0) gb_mvi) (.app2 (.zcmp .lt) gb_mvi (.const 4294967296))
def gb_cf12 : SymTerm := .app2 (.pbin .or) (.app1 .pnot gb_t14) (gb_mvi_pred687 gb_mvi)

def gb_o_f16_col2 : SymTerm :=
  .app2 (.ibin .add ⟨.s, .w64⟩)
    (.app2 (.ibin .add ⟨.s, .w64⟩) (.const (-4))
      (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.app2 (.zbin .emod .int) (.var (.outIndex 3)) (.const 2)) (.const (-2))))
    (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.outIndex 3)) (.const 2))

def gb_o_f16_cy2 : SymTerm := .app2 (.ibin .div ⟨.u, .w64⟩) gb_o_f16_col2 (.const 128)

def gb_o_f16_thr2 : SymTerm :=
  let rc := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) gb_o_f16_col2 (.const 128)
  let rr := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_f16_row (.const 32)
  .app2 (.ibin .or ⟨.u, .w64⟩)
    (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rc (.const 3)) (.const 15)) (.const 0)))
      (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rr (.const 1)) (.const 15)) (.const 4)))
    (.const 0)

def gb_o_fp32_col_k (r : ℕ) : SymTerm :=
  if r = 0 then ga_o_fp32_col else .app2 (.ibin .add ⟨.s, .w64⟩) (.const (-(r * 4 : ℤ))) ga_o_fp32_col

def gb_o_fp32_cy_k (r : ℕ) : SymTerm := .app2 (.ibin .div ⟨.u, .w64⟩) (gb_o_fp32_col_k r) (.const 256)

def gb_o_fp32_thr_k (r : ℕ) : SymTerm :=
  let rc := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) (gb_o_fp32_col_k r) (.const 256)
  let rr := SymTerm.app2 (.ibin .rem ⟨.u, .w64⟩) ga_o_fp32_row (.const 64)
  .app2 (.ibin .or ⟨.u, .w64⟩)
    (.app2 (.ibin .or ⟨.u, .w64⟩)
      (.app2 (.ibin .or ⟨.u, .w64⟩) (.const 0)
        (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rc (.const 4)) (.const 15)) (.const 0)))
      (.app2 (.shl ⟨.u, .w64⟩) (.app2 (.ibin .and ⟨.u, .w64⟩) (.app2 (.shr ⟨.u, .w64⟩) rr (.const 2)) (.const 15)) (.const 4)))
    (.const 0)

end CanonicalTerms

section Proofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [FloorRing 𝕜] [Spec.Transcendental 𝕜]

structure GbCutFacts (summary : StructuralSummary) : Prop where
  hntid : summary.ntid = 256
  hcf2 : gb_cf2 ∈ summary.cutFacts
  hcf4 : gb_cf4 ∈ summary.cutFacts
  hcf7 : gb_cf7 ∈ summary.cutFacts
  hcf10 : gb_cf10 ∈ summary.cutFacts
  hcf11 : gb_cf11 ∈ summary.cutFacts
  hcf12 : gb_cf12 ∈ summary.cutFacts

private theorem gb_eval_t1 {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) :
    evalIntRV rv env M₀ gb_t1 =
      some (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 +
        ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64) := by
  dsimp only [gb_t1, gb_t0]
  exact evalIntRV_add64 (bas := .u)
    (evalIntRV_mulLo64 (bas := .u) (evalIntRV_env_ctaidZ he) (evalIntRV_const rv env M₀ _))
    (evalIntRV_add64 (bas := .u)
      (evalIntRV_mulLo64 (bas := .u) (evalIntRV_env_ctaidY he) (evalIntRV_const rv env M₀ _))
      (evalIntRV_env_ctaidX he))

private theorem gb_eval_t2 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv) :
    evalIntRV rv env M₀ gb_t2 = some (cid.z : ℤ) := by
  have hf := hcuts gb_cf2 hc.hcf2 cid t hg
  dsimp only [gb_cf2] at hf
  have ht2_t : evalIntRV rv (threadEnv L cid t) M₀ gb_t2 =
      some (rv.cuts 28 (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 +
        ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64) 0) :=
    evalIntRV_cutValue (gb_eval_t1 (envAgrees_threadEnv L cid t)) (evalIntRV_const _ _ _ 0)
  have ht2_e : evalIntRV rv env M₀ gb_t2 =
      some (rv.cuts 28 (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 +
        ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64) 0) :=
    evalIntRV_cutValue (gb_eval_t1 he) (evalIntRV_const _ _ _ 0)
  have heq := evalIntRV_zcmp (c := .eq) ht2_t (evalIntRV_env_ctaidZ (envAgrees_threadEnv L cid t))
  rw [holdsInRV_iff_evalIntRV heq] at hf; simp only [Cmp.eval, decide_eq_true_eq] at hf
  split_ifs at hf with h
  · rw [ht2_e, h]
  · omega

private theorem gb_eval_t3_t4 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv) :
    evalIntRV rv env M₀ gb_t3 = some 0 ∧ evalIntRV rv env M₀ gb_t4 = some 1 ∧ cid.z < B := by
  have hlt : cid.z < B := by have := hg.2.2.1; rw [F.hgz] at this; exact this
  have ht2 := gb_eval_t2 hc he hg hcuts
  have hp0 := evalIntRV_env_param (rv := rv) he M₀ F.hload_0; rw [F.hB_eq] at hp0
  have ht3 : evalIntRV rv env M₀ gb_t3 = some 0 := by
    dsimp only [gb_t3]; have h := evalIntRV_setp_s32 (c := .ge) ht2 hp0; have hB := F.hB_lt
    simp only [toSigned_w32_of_lt (by omega : (cid.z : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by omega : (B : ℤ) < 2 ^ 31),
      Cmp.eval, decide_eq_true_eq, show ¬((cid.z : ℤ) ≥ B) by omega, ↓reduceIte] at h
    exact h
  exact ⟨ht3, by dsimp only [gb_t4]; rw [evalIntRV_pnot ht3]; rfl, hlt⟩

private theorem gb_eval_t5 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv) :
    evalIntRV rv env M₀ gb_t5 = some (cid.x : ℤ) := by
  have hf := hcuts gb_cf4 hc.hcf4 cid t hg; dsimp only [gb_cf4] at hf
  have ht3 := (gb_eval_t3_t4 hc F (envAgrees_threadEnv L cid t) hg hcuts).1
  have ht5_t : evalIntRV rv (threadEnv L cid t) M₀ gb_t5 =
      some (rv.cuts 46 (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 +
        ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64) 0) :=
    evalIntRV_cutValue (gb_eval_t1 (envAgrees_threadEnv L cid t)) (evalIntRV_const _ _ _ 0)
  have ht5_e : evalIntRV rv env M₀ gb_t5 =
      some (rv.cuts 46 (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 +
        ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64) 0) :=
    evalIntRV_cutValue (gb_eval_t1 he) (evalIntRV_const _ _ _ 0)
  have heq := evalIntRV_zcmp (c := .eq) ht5_t (evalIntRV_env_ctaidX (envAgrees_threadEnv L cid t))
  rw [holdsInRV_pbin_or_iff ht3 heq] at hf
  rcases hf with h0 | h1
  · omega
  · simp only [Cmp.eval, decide_eq_true_eq] at h1; split_ifs at h1 with h
    · rw [ht5_e, h]
    · omega

private theorem gb_eval_t6 {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (b : Fin B) :
    evalIntRV rv env M₀ gb_t6 = some ((H : ℤ) * (seqlen_q b : ℤ)) := by
  dsimp only [gb_t6]
  have hp88 := evalIntRV_env_param (rv := rv) he M₀ F.hload_88; rw [F.hH_eq] at hp88
  have hp80 := evalIntRV_env_param (rv := rv) he M₀ F.hload_80; rw [← (F.hseq_eq b).1] at hp80
  exact evalIntRV_mulLo32_exact (bas := .s) hp88 hp80 (by positivity) (by have := F.hmax_idx_lt b; omega)

private theorem gb_eval_t13 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (b : Fin B) (hb : (b : ℕ) = cid.z) :
    evalIntRV rv env M₀ gb_t13 = some (numSplits b : ℤ) := by
  dsimp only [gb_t13, gb_t10, gb_t12, gb_t11]
  have ht2 := gb_eval_t2 hc he hg hcuts; rw [← hb] at ht2
  exact evalIntRV_nv_ns F he b ht2

private theorem gb_eval_ns_s {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (b : Fin B) (hb : (b : ℕ) = cid.z) :
    evalIntRV rv env M₀ gb_ns_raw = some (numSplits b : ℤ) ∧ evalIntRV rv env M₀ gb_ns_s = some (numSplits b : ℤ) := by
  have hcz := evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) he; rw [← hb] at hcz
  have h10 : evalIntRV rv env M₀ gb_ns_raw = some (numSplits b : ℤ) := evalIntRV_nv_ns F he b hcz
  have h11 : evalIntRV rv env M₀ gb_ns_s = some (numSplits b : ℤ) := by
    have hs := evalIntRV_signed32_selp h10; rw [toSigned_w32_of_lt (by have := F.hns_lt b; omega)] at hs; exact hs
  exact ⟨h10, h11⟩

private theorem gb_eval_t26_bterm {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (b : Fin B) (hb : (b : ℕ) = cid.z) :
    evalIntRV rv env M₀ gb_t26 = some (bMemOf L M₀ b) ∧
    EvalModRV 64 rv env M₀ gb_lse_bterm (bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) := by
  have ht2 := gb_eval_t2 hc he hg hcuts; rw [← hb] at ht2
  have ht26 : evalIntRV rv env M₀ gb_t26 = some (bMemOf L M₀ b) := by
    dsimp only [gb_t26, gb_t24, gb_t25, gb_t11]
    exact evalIntRV_nv_bMem F he b ht2
  have hbt : EvalModRV 64 rv env M₀ gb_lse_bterm (bMemOf L M₀ b * signedBits .w64 (paramInt L 112 .w64)) := by
    unfold EvalModRV gb_lse_bterm
    have hm := evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param (rv := rv) he M₀ F.hload_112) ht26
    rw [mul_signedBits_w64_emod] at hm; exact hm
  exact ⟨ht26, hbt⟩

private theorem gb_eval_t16_t17_t20 {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalIntRV rv env M₀ gb_t16 = some (t : ℤ) ∧
    evalIntRV rv env M₀ gb_t17 = some ((t % 16 : ℕ) : ℤ) ∧
    evalIntRV rv env M₀ gb_t20 = some ((t / 16 : ℕ) : ℤ) := by
  have htid := evalIntRV_env_tid (rv := rv) (M₀ := M₀) he
  have hs1 := evalIntRV_shr_s32_of_lt (k := 31) htid (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
  have hq1 : (t : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega); rw [hq1] at hs1
  have hs2 := evalIntRV_shr_u32 (k := 28) hs1 (evalIntRV_const _ _ _ 28) (by decide) (by omega) (by omega)
  have hq2 : (0 : ℤ) / 2 ^ 28 = 0 := rfl; rw [hq2] at hs2
  have h16 : evalIntRV rv env M₀ gb_t16 = some (t : ℤ) := by
    dsimp only [gb_t16]; simpa using evalIntRV_add32_exact (bas := .s) htid hs2 (by omega) (by omega)
  have hand := evalIntRV_and32 (bas := .b) h16 (evalIntRV_const _ _ _ 4294967280) (by omega) (by omega) (by norm_num) (by norm_num)
  have hand_eq : ((t : ℤ).toNat &&& (4294967280 : ℤ).toNat) = (t / 16) * 16 := by
    rw [Int.toNat_natCast, show (4294967280 : ℤ).toNat = 4294967280 from rfl]
    have : ∀ x : Fin 256, (x.val &&& 4294967280) = (x.val / 16) * 16 := by decide
    exact this ⟨t, ht⟩
  rw [hand_eq] at hand
  have h17 : evalIntRV rv env M₀ gb_t17 = some ((t % 16 : ℕ) : ℤ) := by
    dsimp only [gb_t17]; have h := evalIntRV_sub32_exact (bas := .s) htid hand (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have h20 : evalIntRV rv env M₀ gb_t20 = some ((t / 16 : ℕ) : ℤ) := by
    dsimp only [gb_t20]; have h := evalIntRV_shr_s32_of_lt (k := 4) h16 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  exact ⟨h16, h17, h20⟩

private theorem gb_eval_t34 {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (b : Fin B) :
    evalIntRV rv env M₀ gb_t34 = some (seqlen_q b : ℤ) := by
  dsimp only [gb_t34]
  have hp176 := evalIntRV_env_param (rv := rv) he M₀ F.hload_176; rw [F.h176_of_b b, ← (F.hseq_eq b).1] at hp176
  exact evalIntRV_cvt_s32_64 (ds := true) hp176 (Nat.cast_nonneg _) (F.hseq_lt b)

private theorem gb_eval_t14_elim {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (h14 : HoldsInRV rv env M₀ gb_t14) :
    ∃ (b : Fin B), (b : ℕ) = cid.z ∧
      (cid.x : ℤ) < ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 16 ∧
      2 ≤ (numSplits b : ℤ) ∧
      evalIntRV rv env M₀ gb_t14 = some 1 ∧
      evalIntRV rv env M₀ gb_t19 = some ((cid.x : ℤ) * 16) ∧
      evalIntRV rv env M₀ gb_t47 = some ((cid.x : ℤ) * 16) := by
  have ⟨_, _, hcz_lt⟩ := gb_eval_t3_t4 hc F he hg hcuts
  let b : Fin B := ⟨cid.z, hcz_lt⟩
  have ⟨_, hns_g⟩ := holdsInRV_pbin_and_elim h14
  have ht5 := gb_eval_t5 hc F he hg hcuts
  have hml := F.hmax_idx_lt b; have hgx := F.hgx_of_b b; rw [← (F.hseq_eq b).1] at hgx
  have hcx_lt : (cid.x : ℤ) < ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 16 := by have := hg.1; rw [mul_comm] at hgx; omega
  have ht13 := gb_eval_t13 hc F he hg hcuts b rfl
  have hns_lt := F.hns_lt b
  have hlt2 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t13 (.const 2)) =
      some (if (numSplits b : ℤ) < 2 then 1 else 0) := by
    have h := evalIntRV_setp_s32 (c := .lt) ht13 (evalIntRV_const rv env M₀ 2)
    simpa [toSigned_w32_of_lt (by omega : (numSplits b : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (2 : ℤ) < 2 ^ 31), Cmp.eval] using h
  rw [holdsInRV_pnot_iff hlt2] at hns_g
  have hns2 : 2 ≤ (numSplits b : ℤ) := by split_ifs at hns_g <;> omega
  have ht14_1 : evalIntRV rv env M₀ gb_t14 = some 1 := by unfold HoldsInRV at h14; rw [evalIntRV, h14]
  have ht19 : evalIntRV rv env M₀ gb_t19 = some ((cid.x : ℤ) * 16) :=
    evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX he) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have ht47 : evalIntRV rv env M₀ gb_t47 = some ((cid.x : ℤ) * 16) :=
    evalIntRV_shl32_exact (bas := .b) (k := 4) ht5 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  exact ⟨b, rfl, hcx_lt, hns2, ht14_1, ht19, ht47⟩

private theorem gb_eval_t14_intro {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (b : Fin B) (hb : (b : ℕ) = cid.z)
    (hcx_lt : (cid.x : ℤ) < ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 16)
    (hml15 : (H : ℤ) * (seqlen_q b : ℤ) + 15 < 2 ^ 31)
    (hns2 : 2 ≤ (numSplits b : ℤ)) :
    evalIntRV rv env M₀ gb_t14 = some 1 := by
  have ⟨_, ht4, _⟩ := gb_eval_t3_t4 hc F he hg hcuts
  have ht5 := gb_eval_t5 hc F he hg hcuts
  have ht6 := gb_eval_t6 (rv := rv) F he b; have hml := F.hmax_idx_lt b
  have hadd15 := evalIntRV_add32_exact (bas := .s) ht6 (evalIntRV_const _ _ _ 15) (by omega) (by omega)
  have hshr1 := evalIntRV_shr_s32_of_lt (k := 31) hadd15 (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
  have hq1 : ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [hq1] at hshr1
  have hshr2 := evalIntRV_shr_u32 (k := 28) hshr1 (evalIntRV_const _ _ _ 28) (by decide) (by omega) (by omega)
  have hq2 : (0 : ℤ) / 2 ^ 28 = 0 := rfl; rw [hq2] at hshr2
  have ht8 : evalIntRV rv env M₀ gb_t8 = some ((H : ℤ) * (seqlen_q b : ℤ) + 15) := by
    dsimp only [gb_t8, gb_t7]; simpa using evalIntRV_add32_exact (bas := .s) hadd15 hshr2 (by omega) (by omega)
  have hshr4 := evalIntRV_shr_s32_of_lt (k := 4) ht8 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have hge_cx := evalIntRV_setp_s32 (c := .ge) ht5 hshr4
  simp only [toSigned_w32_of_lt (by omega : (cid.x : ℤ) < 2 ^ 31),
    toSigned_w32_of_lt (by omega : ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 2 ^ 4 < 2 ^ 31),
    Cmp.eval, decide_eq_true_eq, show ¬((cid.x : ℤ) ≥ ((H : ℤ) * (seqlen_q b : ℤ) + 15) / 2 ^ 4) by omega, ↓reduceIte] at hge_cx
  have ht9 : evalIntRV rv env M₀ gb_t9 = some 1 := by
    dsimp only [gb_t9]; rw [evalIntRV_pbin_and ht4 (by rw [evalIntRV_pnot hge_cx])]; rfl
  have ht13 := gb_eval_t13 hc F he hg hcuts b hb; have hns_lt := F.hns_lt b
  have hlt2 := evalIntRV_setp_s32 (c := .lt) ht13 (evalIntRV_const _ _ _ 2)
  simp only [toSigned_w32_of_lt (by omega : (numSplits b : ℤ) < 2 ^ 31),
    toSigned_w32_of_lt (by norm_num : (2 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq,
    show ¬((numSplits b : ℤ) < 2) by omega, ↓reduceIte] at hlt2
  dsimp only [gb_t14]; rw [evalIntRV_pbin_and ht9 (by rw [evalIntRV_pnot hlt2])]; rfl

private theorem gb_eval_mvi_range {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (h14 : evalIntRV rv (threadEnv L cid t) M₀ gb_t14 = some 1) :
    let cta := (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 +
      ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64)
    let v := rv.cuts 687 cta t
    evalIntRV rv env M₀ gb_mvi = some v ∧ 0 ≤ v ∧ v < 2 ^ 32 ∧
    -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < 256 ∧
    HoldsInRV rv (threadEnv L cid t) M₀
      (.app2 (.pbin .or) gb_nlt_row (.app2 (.zcmp .lt) (gb_signed32 gb_mvi) gb_ns_s)) := by
  intro cta v
  have hf_rng := hcuts gb_cf11 hc.hcf11 cid t hg
  have hf_bdy := hcuts gb_cf12 hc.hcf12 cid t hg
  dsimp only [gb_cf11, gb_cf12, gb_mvi_pred687] at hf_rng hf_bdy
  have hmvi_t : evalIntRV rv (threadEnv L cid t) M₀ gb_mvi = some v :=
    evalIntRV_cutValue (gb_eval_t1 (envAgrees_threadEnv L cid t)) (evalIntRV_env_tid (envAgrees_threadEnv L cid t))
  have hmvi_e : evalIntRV rv env M₀ gb_mvi = some v :=
    evalIntRV_cutValue (gb_eval_t1 he) (evalIntRV_env_tid he)
  have ⟨h0_g, h32_g⟩ := holdsInRV_pbin_and_elim hf_rng
  have hv0 : 0 ≤ v := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ 0) hmvi_t
    rw [holdsInRV_iff_evalIntRV h] at h0_g; simp only [Cmp.eval, decide_eq_true_eq] at h0_g; split_ifs at h0_g <;> omega
  have hv32 : v < 2 ^ 32 := by
    have h := evalIntRV_zcmp (c := .lt) hmvi_t (evalIntRV_const _ _ _ 4294967296)
    rw [holdsInRV_iff_evalIntRV h] at h32_g; simp only [Cmp.eval, decide_eq_true_eq] at h32_g; split_ifs at h32_g <;> omega
  have hbody := holdsInRV_pbin_or_right_of_zero hf_bdy (by rw [evalIntRV_pnot h14]; rfl)
  have h63 := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim hbody).1).1).1
  have ⟨h63a, h63b⟩ := holdsInRV_pbin_and_elim h63
  have ⟨hge_m1, hlt_256⟩ := holdsInRV_pbin_and_elim h63a
  have ht62 : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 gb_mvi) = some (toSigned .w32 v) :=
    evalIntRV_signed32_selp hmvi_t
  have hvm1 : -1 ≤ toSigned .w32 v := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht62
    rw [holdsInRV_iff_evalIntRV h] at hge_m1; simp only [Cmp.eval, decide_eq_true_eq] at hge_m1; split_ifs at hge_m1 <;> omega
  have hv256 : toSigned .w32 v < 256 := by
    have h := evalIntRV_zcmp (c := .lt) ht62 (evalIntRV_const _ _ _ 256)
    rw [holdsInRV_iff_evalIntRV h] at hlt_256; simp only [Cmp.eval, decide_eq_true_eq] at hlt_256; split_ifs at hlt_256 <;> omega
  exact ⟨hmvi_e, hv0, hv32, hvm1, hv256, h63b⟩

private theorem gb_eval_mvi_of_cuts {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (b : Fin B) (hb : (b : ℕ) = cid.z)
    (h14 : evalIntRV rv (threadEnv L cid t) M₀ gb_t14 = some 1)
    (hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ)) :
    ∃ v : ℤ, evalIntRV rv env M₀ gb_mvi = some v ∧ 0 ≤ v ∧ v < 2 ^ 32 ∧
      -1 ≤ toSigned .w32 v ∧ toSigned .w32 v < 256 ∧ toSigned .w32 v < (numSplits b : ℤ) := by
  obtain ⟨hmvi_e, hv0, hv32, hvm1, hv256, h63b⟩ := gb_eval_mvi_range hc he hg hcuts h14
  have hte := envAgrees_threadEnv L cid t; have hml := F.hmax_idx_lt b
  have ht19 : evalIntRV rv (threadEnv L cid t) M₀ gb_t19 = some ((cid.x : ℤ) * 16) :=
    evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX hte) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have ht20 := (gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte (hc.hntid ▸ hg.2.2.2)).2.2
  have ht21 : evalIntRV rv (threadEnv L cid t) M₀ gb_t21 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have ht48 : evalIntRV rv (threadEnv L cid t) M₀ gb_t48 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) := by
    have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have ht6s : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 gb_t6) = some ((H : ℤ) * (seqlen_q b : ℤ)) := by
    have hs := evalIntRV_signed32_selp (gb_eval_t6 (rv := rv) F hte b); rw [toSigned_w32_of_lt hml] at hs; exact hs
  have hnlt : evalIntRV rv (threadEnv L cid t) M₀ gb_nlt_row = some 0 := by
    dsimp only [gb_nlt_row]
    have h := evalIntRV_zcmp (c := .lt) ht48 ht6s; simp only [Cmp.eval, decide_eq_true_eq, hrow_lt, ↓reduceIte] at h
    rw [evalIntRV_pnot h]; rfl
  set cta := (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 + ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64)
  have hmvi_t : evalIntRV rv (threadEnv L cid t) M₀ gb_mvi = some (rv.cuts 687 cta t) :=
    evalIntRV_cutValue (gb_eval_t1 hte) (evalIntRV_env_tid hte)
  have hmvi_s : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 gb_mvi) = some (toSigned .w32 (rv.cuts 687 cta t)) :=
    evalIntRV_signed32_selp hmvi_t
  have hlt_ns := evalIntRV_zcmp (c := .lt) hmvi_s (gb_eval_ns_s (rv := rv) F hte b hb).2
  rw [holdsInRV_pbin_or_iff hnlt hlt_ns] at h63b
  have hvns : toSigned .w32 (rv.cuts 687 cta t) < (numSplits b : ℤ) := by
    rcases h63b with h0 | h1
    · omega
    · simp only [Cmp.eval, decide_eq_true_eq] at h1; split_ifs at h1 <;> omega
  exact ⟨_, hmvi_e, hv0, hv32, hvm1, hv256, hvns⟩

private theorem gb_eval_t23_t28_under_t22 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (b : Fin B) (h22 : evalIntRV rv (threadEnv L cid t) M₀ gb_t22 = some 1)
    (hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ)) :
    let row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
    evalIntRV rv (threadEnv L cid t) M₀ gb_t23 = some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv (threadEnv L cid t) M₀ gb_t28 = some (row % (seqlen_q b : ℤ)) := by
  intro row
  have hte := envAgrees_threadEnv L cid t; have hml := F.hmax_idx_lt b
  have ht19 : evalIntRV rv (threadEnv L cid t) M₀ gb_t19 = some ((cid.x : ℤ) * 16) :=
    evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX hte) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have ht20 := (gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte (hc.hntid ▸ hg.2.2.2)).2.2
  have ht21 : evalIntRV rv (threadEnv L cid t) M₀ gb_t21 = some row :=
    evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have ht48 : evalIntRV rv (threadEnv L cid t) M₀ gb_t48 = some row := by
    have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have ht34 := gb_eval_t34 (rv := rv) F hte b
  have ht49 : evalIntRV rv (threadEnv L cid t) M₀ gb_t49 = some (row / (seqlen_q b : ℤ)) := evalIntRV_zbin_ediv ht48 ht34
  have ht58 : evalIntRV rv (threadEnv L cid t) M₀ gb_t58 = some (row % (seqlen_q b : ℤ)) := evalIntRV_zbin_emod ht48 ht34
  have hnot22 : evalIntRV rv (threadEnv L cid t) M₀ (.app1 .pnot gb_t22) = some 0 := by rw [evalIntRV_pnot h22]; rfl
  set cta := (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 + ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64)
  have ht23_t : evalIntRV rv (threadEnv L cid t) M₀ gb_t23 = some (rv.cuts 676 cta t) :=
    evalIntRV_cutValue (gb_eval_t1 hte) (evalIntRV_env_tid hte)
  have ht28_t : evalIntRV rv (threadEnv L cid t) M₀ gb_t28 = some (rv.cuts 675 cta t) :=
    evalIntRV_cutValue (gb_eval_t1 hte) (evalIntRV_env_tid hte)
  have hf7 := hcuts gb_cf7 hc.hcf7 cid t hg; dsimp only [gb_cf7] at hf7
  have hf10 := hcuts gb_cf10 hc.hcf10 cid t hg; dsimp only [gb_cf10] at hf10
  rw [holdsInRV_pbin_or_iff hnot22 (evalIntRV_zcmp (c := .eq) ht23_t ht49)] at hf7
  rw [holdsInRV_pbin_or_iff hnot22 (evalIntRV_zcmp (c := .eq) ht28_t ht58)] at hf10
  have h23_eq : rv.cuts 676 cta t = row / (seqlen_q b : ℤ) := by
    rcases hf7 with h0 | h1
    · omega
    · simp only [Cmp.eval, decide_eq_true_eq] at h1; split_ifs at h1 <;> omega
  have h28_eq : rv.cuts 675 cta t = row % (seqlen_q b : ℤ) := by
    rcases hf10 with h0 | h1
    · omega
    · simp only [Cmp.eval, decide_eq_true_eq] at h1; split_ifs at h1 <;> omega
  exact ⟨by rw [ht23_t, h23_eq], by rw [ht28_t, h28_eq]⟩

private theorem gb_eval_t30_t36_t37 {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (ht : t < 256)
    (b : Fin B) (hb : (b : ℕ) = cid.z)
    (hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ)) :
    let row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
    evalIntRV rv env M₀ gb_t30 = some (b : ℤ) ∧
    evalIntRV rv env M₀ gb_t36 = some (row / (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ gb_t37 = some (row % (seqlen_q b : ℤ)) ∧
    evalIntRV rv env M₀ gb_t64 = some (row / (seqlen_q b : ℤ)) := by
  intro row
  have hB := F.hB_lt; have hml := F.hmax_idx_lt b; have hseq_lt := F.hseq_lt b; have hH_lt := F.hH_lt
  have hseq_pos : 0 < (seqlen_q b : ℤ) := by
    by_contra h; have : (seqlen_q b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  have ht30 : evalIntRV rv env M₀ gb_t30 = some (b : ℤ) := by
    have hcz := evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) he; rw [← hb] at hcz
    exact evalIntRV_cvt_s32_64 (ds := false) hcz (Nat.cast_nonneg _) (by omega)
  have ht19 : evalIntRV rv env M₀ gb_t19 = some ((cid.x : ℤ) * 16) :=
    evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX he) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have ht31 : evalIntRV rv env M₀ gb_t31 = some ((t / 16 : ℕ) : ℤ) := by
    dsimp only [gb_t31]
    have h := evalIntRV_div_s32 (evalIntRV_env_tid he) (evalIntRV_const rv env M₀ 16) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have ht32 : evalIntRV rv env M₀ gb_t32 = some row := evalIntRV_add32_exact (bas := .s) ht19 ht31 (by omega) (by omega)
  have ht33 : evalIntRV rv env M₀ gb_t33 = some row := by
    have hs := evalIntRV_signed32_selp_u64 ht32; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have ht34 := gb_eval_t34 (rv := rv) F he b
  have ht35 : evalIntRV rv env M₀ gb_t35 = some (row / (seqlen_q b : ℤ)) := evalIntRV_zbin_ediv ht33 ht34
  obtain ⟨hdiv_nn, hdiv_lt, hrem_nn, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
  have hdiv_lt31 : row / (seqlen_q b : ℤ) < 2 ^ 31 := lt_trans hdiv_lt hH_lt
  have hrem_lt31 : row % (seqlen_q b : ℤ) < 2 ^ 31 := lt_trans hrem_lt hseq_lt
  have ht36 : evalIntRV rv env M₀ gb_t36 = some (row / (seqlen_q b : ℤ)) :=
    evalIntRV_cvt_s32_64 (ds := false) ht35 hdiv_nn hdiv_lt31
  have ht37 : evalIntRV rv env M₀ gb_t37 = some (row % (seqlen_q b : ℤ)) :=
    evalIntRV_cvt_s32_64 (ds := false) (evalIntRV_zbin_emod ht33 ht34) hrem_nn hrem_lt31
  have ht64 : evalIntRV rv env M₀ gb_t64 = some (row / (seqlen_q b : ℤ)) := by
    have hlt := evalIntRV_setp_s32 (c := .lt) ht32 (gb_eval_t6 F he b)
    simp only [toSigned_w32_of_lt (by omega : row < 2 ^ 31), toSigned_w32_of_lt hml,
      Cmp.eval, decide_eq_true_eq, show row < (H : ℤ) * (seqlen_q b : ℤ) from hrow_lt, ↓reduceIte] at hlt
    have hsel : evalIntRV rv env M₀ (.app3 .selp (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t32 gb_t6) gb_t35 (.const 4294967295)) =
        some (row / (seqlen_q b : ℤ)) := by rw [evalIntRV, evalRunVal_selp_true hlt]; exact ht35
    exact evalIntRV_cvt_s32_64 (ds := false) hsel hdiv_nn hdiv_lt31
  exact ⟨ht30, ht36, ht37, ht64⟩

private theorem gb_eval_t55_elim {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (h14 : HoldsInRV rv env M₀ gb_t14) (h54 : HoldsInRV rv env M₀ gb_t54) :
    ∃ (b : Fin B), (b : ℕ) = cid.z ∧ 2 ≤ (numSplits b : ℤ) ∧
      (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) ∧
      (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4 + 3 < (Dv : ℤ) ∧
      evalIntRV rv env M₀ gb_t14 = some 1 ∧
      evalIntRV rv env M₀ gb_t50 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) / (seqlen_q b : ℤ)) ∧
      evalIntRV rv env M₀ gb_t51 = some (((t % 16 : ℕ) : ℤ) * 4) ∧
      evalIntRV rv env M₀ gb_t52 = some ((cid.y : ℤ) * 64) ∧
      evalIntRV rv env M₀ gb_t58 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) % (seqlen_q b : ℤ)) := by
  obtain ⟨b, hb, hcx_lt, hns2, ht14_1, ht19, ht47⟩ := gb_eval_t14_elim hc F he hg hcuts h14
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨_, ht17, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) he ht_lt
  have hml := F.hmax_idx_lt b; have hDv_lt := F.hDv_lt; have hgy := F.hgy
  have hcy_lt : (cid.y : ℤ) < ((Dv : ℤ) + 63) / 64 := by have := hg.2.1; omega
  have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have ht51 : evalIntRV rv env M₀ gb_t51 = some (((t % 16 : ℕ) : ℤ) * 4) :=
    evalIntRV_shl32_exact (bas := .b) (k := 2) ht17 (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  have ht52 : evalIntRV rv env M₀ gb_t52 = some ((cid.y : ℤ) * 64) :=
    evalIntRV_shl32_exact (bas := .b) (k := 6) (evalIntRV_env_ctaidY he) (evalIntRV_const _ _ _ 6) (by decide) (by omega) (by omega)
  have hcx_b : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < 2 ^ 31 := by omega
  have hadd_row := evalIntRV_add32_exact (bas := .s) ht47 ht20 (by omega) (by omega)
  have hlt_row := evalIntRV_setp_s32 (c := .lt) hadd_row (gb_eval_t6 F he b)
  simp only [toSigned_w32_of_lt hcx_b, toSigned_w32_of_lt hml, Cmp.eval, decide_eq_true_eq] at hlt_row
  have ht21 : evalIntRV rv env M₀ gb_t21 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have ht48 : evalIntRV rv env M₀ gb_t48 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) := by
    have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt hcx_b] at hs; exact hs
  have ht34 := gb_eval_t34 (rv := rv) F he b
  have ht49 : evalIntRV rv env M₀ gb_t49 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) / (seqlen_q b : ℤ)) :=
    evalIntRV_zbin_ediv ht48 ht34
  have ht58 : evalIntRV rv env M₀ gb_t58 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) % (seqlen_q b : ℤ)) :=
    evalIntRV_zbin_emod ht48 ht34
  have hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    by_contra hge
    have hlt0 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_t47 gb_t20) gb_t6) = some 0 := by
      rw [hlt_row, if_neg hge]
    have ht50 : evalIntRV rv env M₀ gb_t50 = some 4294967295 := by
      dsimp only [gb_t50]; rw [evalIntRV, evalRunVal_selp_false hlt0 (by decide)]; rfl
    have hlt0_50 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t50 (.const 0)) = some 1 := by
      have h := evalIntRV_setp_s32 (c := .lt) ht50 (evalIntRV_const _ _ _ 0)
      simpa [toSigned_w32_of_ge (by norm_num : (2 : ℤ) ^ 31 ≤ 4294967295),
        toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using h
    have ht53_1 : evalIntRV rv env M₀ gb_t53 = some 1 := evalIntRV_pbin_or_left hlt0_50
    dsimp only [gb_t54] at h54; rw [holdsInRV_pnot_iff ht53_1] at h54; omega
  have hlt1 : evalIntRV rv env M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_t47 gb_t20) gb_t6) = some 1 := by
    rw [hlt_row, if_pos hrow_lt]
  have ht50 : evalIntRV rv env M₀ gb_t50 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) / (seqlen_q b : ℤ)) := by
    dsimp only [gb_t50]; rw [evalIntRV, evalRunVal_selp_true hlt1]; exact ht49
  have hp20 := evalIntRV_env_param (rv := rv) he M₀ F.hload_20; rw [F.hDv_eq] at hp20
  have hsub_d := evalIntRV_sub32_exact (bas := .s) hp20 ht52 (by omega) (by omega)
  have hge_d := evalIntRV_setp_s32 (c := .ge) ht51 hsub_d
  simp only [toSigned_w32_of_lt (by omega : ((t % 16 : ℕ) : ℤ) * 4 < 2 ^ 31),
    toSigned_w32_of_lt (by omega : (Dv : ℤ) - (cid.y : ℤ) * 64 < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hge_d
  have hd_lt : (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4 < (Dv : ℤ) := by
    by_contra hle
    have h1 : evalIntRV rv env M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t51
        (.app2 (.ibin .sub ⟨.s, .w32⟩) (.var (.param 20 .w32)) gb_t52)) = some 1 := by rw [hge_d, if_pos (by omega)]
    dsimp only [gb_t54, gb_t53] at h54; rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_right h1)] at h54; omega
  have hDv_mod4 := F.hDv_mod4
  exact ⟨b, hb, hns2, hrow_lt, by omega, ht14_1, ht50, ht51, ht52, ht58⟩

private theorem gb_eval_t68 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)} (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) :
    evalIntRV rv env M₀ gb_t66 = some (((t % 16 : ℕ) : ℤ) * 4) ∧
    evalIntRV rv env M₀ gb_t67 = some ((cid.y : ℤ) * 64) ∧
    evalIntRV rv env M₀ gb_t68 = some ((cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4) := by
  have ht : t < 256 := hc.hntid ▸ hg.2.2.2; have hDv_lt := F.hDv_lt; have hgy := F.hgy
  have hcy_lt : (cid.y : ℤ) < ((Dv : ℤ) + 63) / 64 := by have := hg.2.1; omega
  have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have ht65 : evalIntRV rv env M₀ gb_t65 = some ((t % 16 : ℕ) : ℤ) := by
    dsimp only [gb_t65]
    have h := evalIntRV_rem_s32 (rv := rv) (M := M₀) (evalIntRV_env_tid he) (evalIntRV_const _ _ _ 16) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have ht66 : evalIntRV rv env M₀ gb_t66 = some (((t % 16 : ℕ) : ℤ) * 4) :=
    evalIntRV_mulLo64_exact (bas := .s) (evalIntRV_cvt_s32_64 (ds := false) ht65 (by omega) (by omega))
      (evalIntRV_const _ _ _ 4) (by omega) (by omega)
  have ht67 : evalIntRV rv env M₀ gb_t67 = some ((cid.y : ℤ) * 64) :=
    evalIntRV_mulLo64_exact (bas := .s) (evalIntRV_cvt_s32_64 (ds := false) (evalIntRV_env_ctaidY he) (by omega) (by omega))
      (evalIntRV_const _ _ _ 64) (by omega) (by omega)
  have ht68 : evalIntRV rv env M₀ gb_t68 = some ((cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4) := by
    dsimp only [gb_t68]
    have h := evalIntRV_add64_exact (bas := .s) ht66 ht67 (by omega) (by omega); rw [h, Option.some.injEq]; ring
  exact ⟨ht66, ht67, ht68⟩

private theorem gb_eval_t63_o_addr {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (b : Fin B) (hb : (b : ℕ) = cid.z)
    (hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ))
    (ht50 : evalIntRV rv env M₀ gb_t50 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) / (seqlen_q b : ℤ)))
    (ht51 : evalIntRV rv env M₀ gb_t51 = some (((t % 16 : ℕ) : ℤ) * 4))
    (ht52 : evalIntRV rv env M₀ gb_t52 = some ((cid.y : ℤ) * 64))
    (ht58 : evalIntRV rv env M₀ gb_t58 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) % (seqlen_q b : ℤ)))
    (sh : ℕ) (hsh : sh < 64) :
    let row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
    let d0 : ℤ := (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4
    evalIntRV rv env M₀ (gb_t63 (sh : ℤ)) = some ((paramInt L 120 .w64 +
      (bMemOf L M₀ b * signedBits .w64 (paramInt L 144 .w64) +
       (row % (seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 128 .w64) +
       (row / (seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 136 .w64) + d0) * (2 ^ sh : ℤ)) % 2 ^ 64) := by
  intro row d0
  have hseq_pos : 0 < (seqlen_q b : ℤ) := by
    by_contra h; have : (seqlen_q b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt; have hgy := F.hgy
  have hcy_lt : (cid.y : ℤ) < ((Dv : ℤ) + 63) / 64 := by have := hg.2.1; omega
  have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have ht56 := evalIntRV_cvt_s32_64 (ds := true) ht51 (by omega) (by omega)
  have ht57 := evalIntRV_cvt_s32_64 (ds := true) ht52 (by omega) (by omega)
  have ht59 := evalIntRV_cvt_s32_64 (ds := true) ht58 (Int.emod_nonneg _ (ne_of_gt hseq_pos)) (lt_trans (Int.emod_lt_of_pos _ hseq_pos) hseq_lt)
  have ht50_c := evalIntRV_cvt_s32_64 (ds := true) ht50 (Int.ediv_nonneg (by omega) (le_of_lt hseq_pos)) (lt_trans (Int.ediv_lt_of_lt_mul hseq_pos (by linarith)) hH_lt)
  have ht26 := (gb_eval_t26_bterm hc F he hg hcuts b hb).1
  dsimp only [gb_t63, gb_t62, gb_t61, gb_t60, gb_t56, gb_t57, gb_t59]
  have h1 := evalIntRV_add64 (bas := .s) (evalIntRV_add64 (bas := .s) ht56 ht57) (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param he M₀ F.hload_128) ht59)
  have h2 := evalIntRV_add64 (bas := .s) h1 (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param he M₀ F.hload_136) ht50_c)
  have h3 := evalIntRV_add64 (bas := .s) h2 (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param he M₀ F.hload_144) ht26)
  have h4 := evalIntRV_shl64 (bas := .b) (k := sh) h3 (evalIntRV_const _ _ _ (sh : ℤ)) (le_of_lt hsh)
  have h5 := evalIntRV_add64 (bas := .s) (evalIntRV_env_param he M₀ F.hload_120) h4
  rw [h5, Option.some.injEq]
  rw [← mod64_eq_of_signed3 (s1 := paramInt L 144 .w64) (s2 := paramInt L 128 .w64) (s3 := paramInt L 136 .w64)]
  simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
  congr 1; dsimp only [d0]; ring

theorem gb_lse_write_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {w : WriteEventSummary}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hloop : w.loop = none) (hbytes : w.bytes = 4) (hspan : w.span = 1)
    (hguard : w.guard = gb_t22)
    (haddr : w.addr = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 152 .w64)) gb_t29)
    (helem : w.elem = { view := 1, indices := [gb_t30, gb_t36, gb_t37] }) :
    summary.WriteEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv w := by
  intro cid t hg; rw [hloop]; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢; rw [hguard] at hgd
  have ⟨h15, hrem⟩ := holdsInRV_pbin_and_elim hgd
  have ⟨h14, _⟩ := holdsInRV_pbin_and_elim h15
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, hcx_lt, _, _, ht19, _⟩ := gb_eval_t14_elim hc F hte hg hcuts h14
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨_, _, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte ht_lt
  have hml := F.hmax_idx_lt b; have hcx_b : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < 2 ^ 31 := by omega
  have ht21 : evalIntRV rv (threadEnv L cid t) M₀ gb_t21 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have hge_e := evalIntRV_setp_s32 (c := .ge) ht21 (gb_eval_t6 F hte b)
  simp only [toSigned_w32_of_lt hcx_b, toSigned_w32_of_lt hml, Cmp.eval, decide_eq_true_eq] at hge_e
  have hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    by_contra hge
    have h1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t21 gb_t6) = some 1 := by rw [hge_e, if_pos (by omega)]
    rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_right h1)] at hrem; omega
  have h22_1 : evalIntRV rv (threadEnv L cid t) M₀ gb_t22 = some 1 := by unfold HoldsInRV at hgd; rw [evalIntRV, hgd]
  have ⟨ht23, ht28⟩ := gb_eval_t23_t28_under_t22 hc (rv := rv) F hg hcuts b h22_1 hrow_lt
  have ⟨ht30, ht36, ht37, _⟩ := gb_eval_t30_t36_t37 (rv := rv) F hte ht_lt b hb hrow_lt
  have ht26 := (gb_eval_t26_bterm hc (rv := rv) F hte hg hcuts b hb).1
  set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by
    by_contra h; have : (seq_f sz b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  obtain ⟨hdiv_nn, hdiv_lt, hrem_nn, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
  let h_f : Fin (H_f sz) := ⟨(row / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(row % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = row / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = row % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  have F' : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) := by
    rw [hBM, hBK, hMS]; exact F
  refine finish_lse_write_nv cfg F' hlay (by rw [helem]) hbytes hspan b h_f i_f ?_ ?_
  · rw [haddr]; dsimp only [gb_t29, gb_t27]
    have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b
    have h1 := evalIntRV_add64 (bas := .s)
      (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param hte M₀ F.hload_160) (evalIntRV_cvt_s32_64 (ds := true) ht23 hdiv_nn (by omega)))
      (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param hte M₀ F.hload_168) ht26)
    have h2 := evalIntRV_add64 (bas := .s) h1 (evalIntRV_cvt_s32_64 (ds := true) ht28 hrem_nn (by omega))
    have h3 := evalIntRV_shl64 (bas := .b) (k := 2) h2 (evalIntRV_const _ _ _ 2) (by decide)
    have h4 := evalIntRV_add64 (bas := .s) (evalIntRV_env_param hte M₀ F.hload_152) h3
    rw [h4, Option.some.injEq]
    have hrearr : bMemOf L M₀ b * signedBits .w64 (paramInt L 168 .w64) + (i_f : ℤ) + (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64) =
        (h_f : ℤ) * signedBits .w64 (paramInt L 160 .w64) + bMemOf L M₀ b * signedBits .w64 (paramInt L 168 .w64) + (i_f : ℤ) := by ring
    rw [hrearr, ← mod64_eq_of_signed2 (s1 := paramInt L 160 .w64) (s2 := paramInt L 168 .w64), hhf, hif]
    simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
    congr 1; ring
  · rw [helem]; simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht36, ht37, hhf, hif,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

theorem gb_o_write_lands_k {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {w : WriteEventSummary}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (dOff span sh : ℕ) (hdOff : dOff + span ≤ 4) (hspan_pos : 0 < span)
    (hfmt : (span = 2 ∧ cfg.oFmt.regWidth? = some .w16 ∧ sh = 1 ∧ dOff % 2 = 0) ∨
            (span = 1 ∧ cfg.oFmt.regWidth? = some .w32 ∧ sh = 2))
    (hloop : w.loop = none) (hbytes : w.bytes = 4) (hspan : w.span = span)
    (hguard : w.guard = gb_t55)
    (haddr : w.addr = if dOff = 0 then gb_t63 (sh : ℤ)
      else .app2 (.ibin .add ⟨.b, .w64⟩) (gb_t63 (sh : ℤ)) (.const ((dOff * 2 ^ sh : ℕ) : ℤ)))
    (helem : w.elem = { view := 0, indices := [gb_t30, gb_t37, gb_t64, gb_dIdx dOff] }) :
    summary.WriteEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv w := by
  intro cid t hg; rw [hloop]; refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢; rw [hguard] at hgd
  have ⟨h14, h54⟩ := holdsInRV_pbin_and_elim hgd
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, _, hrow_lt, hd3_lt, _, ht50, ht51, ht52, ht58⟩ := gb_eval_t55_elim hc F hte hg hcuts h14 h54
  set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
  set d0 : ℤ := (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨ht30, _, ht37, ht64⟩ := gb_eval_t30_t36_t37 (rv := rv) F hte ht_lt b hb hrow_lt
  have ⟨ht66, ht67, ht68⟩ := gb_eval_t68 hc (rv := rv) F hte hg
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by
    by_contra h; have : (seq_f sz b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  obtain ⟨hdiv_nn, hdiv_lt, hrem_nn, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
  let i_f : Fin (seq_f sz b) := ⟨(row % (seq_f sz b : ℤ)).toNat, by omega⟩
  let h_f : Fin (H_f sz) := ⟨(row / (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = row / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = row % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  have hDv_lt := F.hDv_lt
  have hd_ev : evalIntRV rv (threadEnv L cid t) M₀ (gb_dIdx dOff) = some (d0 + (dOff : ℤ)) := by
    dsimp only [gb_dIdx]; split_ifs with hk0
    · subst hk0; rw [ht68, Option.some.injEq]; dsimp only [d0]; omega
    · have h1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ (dOff : ℤ)) ht66 (by omega) (by omega)
      have h2 := evalIntRV_add64_exact (bas := .s) h1 ht67 (by omega) (by omega)
      rw [h2, Option.some.injEq]; dsimp only [d0]; omega
  have hsh_lt : sh < 64 := by rcases hfmt with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl⟩ <;> decide
  have ht63 := gb_eval_t63_o_addr hc (rv := rv) F hte hg hcuts b hb hrow_lt ht50 ht51 ht52 ht58 sh hsh_lt
  have haddr_e : evalIntRV rv (threadEnv L cid t) M₀ w.addr =
      some ((paramInt L 120 .w64 + (bMemOf L M₀ b * signedBits .w64 (paramInt L 144 .w64) +
        (i_f : ℤ) * signedBits .w64 (paramInt L 128 .w64) + (h_f : ℤ) * signedBits .w64 (paramInt L 136 .w64) +
        (d0 + (dOff : ℤ))) * (2 ^ sh : ℤ)) % 2 ^ 64) := by
    rw [haddr]; split_ifs with hk0
    · subst hk0; rw [ht63, Option.some.injEq, hhf, hif]; dsimp only [row, d0]; simp only [Nat.cast_zero, add_zero]
    · have ha := evalIntRV_add64 (bas := .b) ht63 (evalIntRV_const _ _ _ ((dOff * 2 ^ sh : ℕ) : ℤ))
      rw [ha, Option.some.injEq, Int.emod_add_emod, hhf, hif]; dsimp only [row, d0]; push_cast; congr 1; ring
  have F' : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) := by
    rw [hBM, hBK, hMS]; exact F
  rcases hfmt with ⟨rfl, hoW, rfl, hd2⟩ | ⟨rfl, hoW, rfl⟩
  · refine finish_o_write_f16_nv cfg hoW F' hlay (by rw [helem]) hbytes hspan b i_f h_f
      (d0 := d0) (lane := (dOff : ℤ)) ⟨(cid.y : ℤ) * 32 + ((t % 16 : ℕ) : ℤ) * 2 + (dOff / 2 : ℕ), by dsimp only [d0]; omega⟩
      (by dsimp only [d0]; omega) (by omega) ?_ ?_
    · exact haddr_e
    · rw [helem]; simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht37, ht64, hd_ev, hhf, hif,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; rfl
  · let d_f : Fin (Dv_f sz) := ⟨(d0 + (dOff : ℤ)).toNat, by omega⟩
    have hdf : (d_f : ℤ) = d0 + (dOff : ℤ) := by dsimp only [d_f]; omega
    refine finish_o_write_fp32_nv cfg hoW F' hlay (by rw [helem]) hbytes hspan b i_f h_f d_f ?_ ?_
    · rw [hdf]; exact haddr_e
    · rw [helem]; simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht37, ht64, hd_ev, hhf, hif, hdf,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; rfl

theorem gb_lse_read_lands_k {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (k16 : ℕ) (hk : k16 ≤ 240)
    (hr_loop : r.loop = none) (hr_bytes : r.bytes = 4)
    (hr_guard : r.guard = .app2 (.pbin .and) gb_lse_g (.app2 (.setp .lt ⟨.s, .w32⟩) (gb_lse_split k16) gb_t13))
    (hr_addr : r.addr = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 72 .w64)) (.app2 (.shl ⟨.b, .w64⟩) (gb_lse_addrIdx k16) (.const 2)))
    (hr_lift : r.lift = .elems { view := 1, indices := [gb_t30,
      if k16 = 0 then gb_lse_sIdx else .app2 (.ibin .add ⟨.s, .w64⟩) (.const (k16 : ℤ)) gb_lse_sIdx, gb_lse_ih, gb_lse_ii] } 1) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  unfold StructuralSummary.ReadEventLandsRV; rw [hr_lift]; intro cid t hg; rw [hr_loop]
  refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢; rw [hr_guard] at hgd
  have ⟨h106, hslt_g⟩ := holdsInRV_pbin_and_elim hgd
  have ⟨h14, hrow_g⟩ := holdsInRV_pbin_and_elim h106
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, hcx_lt, _, _, ht19, ht47⟩ := gb_eval_t14_elim hc F hte hg hcuts h14
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨_, ht17, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte ht_lt
  have hml := F.hmax_idx_lt b; have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide); have hdiv16 : t / 16 < 16 := by omega
  have hrow_b : (cid.x : ℤ) * 16 + ((t % 16 : ℕ) : ℤ) < 2 ^ 31 := by omega
  have hge_r := evalIntRV_setp_s32 (c := .ge) (evalIntRV_add32_exact (bas := .s) ht47 ht17 (by omega) (by omega)) (gb_eval_t6 F hte b)
  simp only [toSigned_w32_of_lt hrow_b, toSigned_w32_of_lt hml, Cmp.eval, decide_eq_true_eq] at hge_r
  rw [holdsInRV_pnot_iff hge_r] at hrow_g
  have hrow_lt : (cid.x : ℤ) * 16 + ((t % 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by split_ifs at hrow_g <;> omega
  have hsp_e : evalIntRV rv (threadEnv L cid t) M₀ (gb_lse_split k16) = some (((t / 16 + k16 : ℕ) : ℤ)) := by
    dsimp only [gb_lse_split]; split_ifs with hk0
    · subst hk0; simpa using ht20
    · have ha := evalIntRV_add32_exact (bas := .s) ht20 (evalIntRV_const _ _ _ (k16 : ℤ)) (by omega) (by omega)
      rw [ha, Option.some.injEq]; push_cast; rfl
  have ht13 := gb_eval_t13 hc (rv := rv) F hte hg hcuts b hb; have hns_lt := F.hns_lt b
  have hslt_e := evalIntRV_setp_s32 (c := .lt) hsp_e ht13
  simp only [toSigned_w32_of_lt (by omega : ((t / 16 + k16 : ℕ) : ℤ) < 2 ^ 31),
    toSigned_w32_of_lt (by omega : (ns_f sz b : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hslt_e
  rw [holdsInRV_iff_evalIntRV hslt_e] at hslt_g
  have hs_lt : t / 16 + k16 < ns_f sz b := by split_ifs at hslt_g <;> omega
  set row : ℤ := (cid.x : ℤ) * 16 + ((t % 16 : ℕ) : ℤ)
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by
    by_contra h; have : (seq_f sz b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  obtain ⟨hdiv_nn, hdiv_lt, hrem_nn, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
  let s_f : Fin (ns_f sz b) := ⟨t / 16 + k16, hs_lt⟩
  let h_f : Fin (H_f sz) := ⟨(row / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(row % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b
  have ht30 : evalIntRV rv (threadEnv L cid t) M₀ gb_t30 = some (b : ℤ) := by
    have hcz := evalIntRV_env_ctaidZ (rv := rv) (M₀ := M₀) hte; rw [← hb] at hcz
    exact evalIntRV_cvt_s32_64 (ds := false) hcz (Nat.cast_nonneg _) (by omega)
  have ht115 : evalIntRV rv (threadEnv L cid t) M₀ gb_lse_sIdx = some ((t / 16 : ℕ) : ℤ) := by
    have hd := evalIntRV_div_s32 (rv := rv) (M := M₀) (evalIntRV_env_tid hte) (evalIntRV_const _ _ _ 16) (by omega) (by omega) (by norm_num) (by norm_num)
    have hq : (t : ℤ) / 16 = ((t / 16 : ℕ) : ℤ) := by omega
    rw [hq] at hd; exact evalIntRV_cvt_s32_64 (ds := false) hd (by omega) (by omega)
  have hs_idx : evalIntRV rv (threadEnv L cid t) M₀
      (if k16 = 0 then gb_lse_sIdx else .app2 (.ibin .add ⟨.s, .w64⟩) (.const (k16 : ℤ)) gb_lse_sIdx) = some (s_f : ℤ) := by
    split_ifs with hk0
    · rw [ht115, Option.some.injEq]; dsimp only [s_f]; omega
    · have ha := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ (k16 : ℤ)) ht115 (by omega) (by omega)
      rw [ha, Option.some.injEq]; dsimp only [s_f]; omega
  have ht65 : evalIntRV rv (threadEnv L cid t) M₀ gb_t65 = some ((t % 16 : ℕ) : ℤ) := by
    dsimp only [gb_t65]
    have h := evalIntRV_rem_s32 (rv := rv) (M := M₀) (evalIntRV_env_tid hte) (evalIntRV_const _ _ _ 16) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have ht116 : evalIntRV rv (threadEnv L cid t) M₀ gb_lse_irow = some row := evalIntRV_add32_exact (bas := .s) ht19 ht65 (by omega) (by omega)
  have ht117 : evalIntRV rv (threadEnv L cid t) M₀ gb_lse_irowS = some row := by
    have hs := evalIntRV_signed32_selp_u64 ht116; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have ht34 := gb_eval_t34 (rv := rv) F hte b
  have hdiv_lt31 : row / (seq_f sz b : ℤ) < 2 ^ 31 := lt_trans hdiv_lt hH_lt
  have hrem_lt31 : row % (seq_f sz b : ℤ) < 2 ^ 31 := lt_trans hrem_lt hseq_lt
  have ht118 : evalIntRV rv (threadEnv L cid t) M₀ gb_lse_ih = some (h_f : ℤ) := by
    dsimp only [gb_lse_ih]
    have hc := evalIntRV_cvt_s32_64 (ds := false) (evalIntRV_zbin_ediv ht117 ht34) hdiv_nn hdiv_lt31
    rw [hc, Option.some.injEq]; dsimp only [h_f]; omega
  have ht119 : evalIntRV rv (threadEnv L cid t) M₀ gb_lse_ii = some (i_f : ℤ) := by
    dsimp only [gb_lse_ii]
    have hc := evalIntRV_cvt_s32_64 (ds := false) (evalIntRV_zbin_emod ht117 ht34) hrem_nn hrem_lt31
    rw [hc, Option.some.injEq]; dsimp only [i_f]; omega
  have hbt := (gb_eval_t26_bterm hc (rv := rv) F hte hg hcuts b hb).2
  have F' : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) := by
    rw [hBM, hBK, hMS]; exact F
  refine finish_lseaccum_read_nv cfg F' hlay (r := r)
    (elem := { view := 1, indices := [gb_t30,
      if k16 = 0 then gb_lse_sIdx else .app2 (.ibin .add ⟨.s, .w64⟩) (.const (k16 : ℤ)) gb_lse_sIdx, gb_lse_ih, gb_lse_ii] })
    rfl hr_bytes b s_f h_f i_f ?_ ?_
  · rw [hr_addr]; dsimp only [gb_lse_addrIdx, gb_lse_base, gb_lse_hb, gb_lse_i, gb_lse_h, gb_lse_rowS, gb_lse_row]
    have h := evalIntRV_lse_accum_addr_hbis hte F.hload_72 F.hload_96 F.hload_104
      ht19 ht17 ht34 hbt hsp_e (by omega) (by omega) hseq_pos (by omega) (by omega)
    dsimp only at h; rw [h, Option.some.injEq]
    have hs_eq : (s_f : ℤ) = ((t / 16 + k16 : ℕ) : ℤ) := rfl
    have hh_eq : (h_f : ℤ) = row / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
    have hi_eq : (i_f : ℤ) = row % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
    rw [hs_eq, hh_eq, hi_eq]
  · simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, hs_idx, ht118, ht119,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append]; rfl

private theorem gb_eval_oa_base {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (b : Fin B) (hb : (b : ℕ) = cid.z)
    (hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ))
    (ht51 : evalIntRV rv env M₀ gb_t51 = some (((t % 16 : ℕ) : ℤ) * 4))
    (ht52 : evalIntRV rv env M₀ gb_t52 = some ((cid.y : ℤ) * 64))
    (ht58 : evalIntRV rv env M₀ gb_t58 = some (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) % (seqlen_q b : ℤ))) :
    let row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
    let d0 : ℤ := (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4
    EvalModRV 64 rv env M₀ gb_oa_base
      (bMemOf L M₀ b * signedBits .w64 (paramInt L 64 .w64) +
       (row % (seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 40 .w64) +
       (row / (seqlen_q b : ℤ)) * signedBits .w64 (paramInt L 56 .w64) + d0) := by
  intro row d0
  have hseq_pos : 0 < (seqlen_q b : ℤ) := by
    by_contra h; have : (seqlen_q b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt; have hgy := F.hgy; have hml := F.hmax_idx_lt b
  have hcy_lt : (cid.y : ℤ) < ((Dv : ℤ) + 63) / 64 := by have := hg.2.1; omega
  have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide)
  have ht56 := evalIntRV_cvt_s32_64 (ds := true) ht51 (by omega) (by omega)
  have ht57 := evalIntRV_cvt_s32_64 (ds := true) ht52 (by omega) (by omega)
  have ht59 := evalIntRV_cvt_s32_64 (ds := true) ht58 (Int.emod_nonneg _ (ne_of_gt hseq_pos)) (lt_trans (Int.emod_lt_of_pos _ hseq_pos) hseq_lt)
  have ht19 : evalIntRV rv env M₀ gb_t19 = some ((cid.x : ℤ) * 16) :=
    evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX he) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have ht20 := (gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) he (hc.hntid ▸ hg.2.2.2)).2.2
  have ht21 : evalIntRV rv env M₀ gb_t21 = some row := evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have ht48 : evalIntRV rv env M₀ gb_t48 = some row := by
    have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have ht49_c := evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_zbin_ediv ht48 (gb_eval_t34 (rv := rv) F he b))
    (Int.ediv_nonneg (by omega) (le_of_lt hseq_pos)) (lt_trans (Int.ediv_lt_of_lt_mul hseq_pos (by linarith)) hH_lt)
  have ht26 := (gb_eval_t26_bterm hc (rv := rv) F he hg hcuts b hb).1
  unfold EvalModRV gb_oa_base gb_oa_t150 gb_t49 gb_t56 gb_t57 gb_t59
  have h1 := evalIntRV_add64 (bas := .s) (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param he M₀ F.hload_64) ht26) ht57
  have h2 := evalIntRV_add64 (bas := .s) h1 (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param he M₀ F.hload_56) ht49_c)
  have h3 := evalIntRV_add64 (bas := .s) h2 (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param he M₀ F.hload_40) ht59)
  have h4 := evalIntRV_add64 (bas := .s) h3 ht56
  rw [h4, Option.some.injEq]
  set s40 := signedBits .w64 (paramInt L 40 .w64); set s56 := signedBits .w64 (paramInt L 56 .w64); set s64 := signedBits .w64 (paramInt L 64 .w64)
  obtain ⟨k40, hk40⟩ := signedBits_w64_exists (paramInt L 40 .w64)
  obtain ⟨k56, hk56⟩ := signedBits_w64_exists (paramInt L 56 .w64)
  obtain ⟨k64, hk64⟩ := signedBits_w64_exists (paramInt L 64 .w64)
  simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
  refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd
    ⟨k64 * bMemOf L M₀ b + k56 * (row / (seqlen_q b : ℤ)) + k40 * (row % (seqlen_q b : ℤ)), ?_⟩)
  change paramInt L 40 .w64 = s40 + k40 * 2 ^ 64 at hk40
  change paramInt L 56 .w64 = s56 + k56 * 2 ^ 64 at hk56
  change paramInt L 64 .w64 = s64 + k64 * 2 ^ 64 at hk64
  rw [hk40, hk56, hk64]; dsimp only [d0]; ring

private theorem gb_oaccum_finish {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    {cid : Dim3} {t : Nat} {env : Var → Option (Val 𝕜)}
    (he : EnvAgrees L cid t env) (hg : InGrid L summary.ntid cid t)
    (b : Fin (B_f sz)) (hb : (b : ℕ) = cid.z)
    (hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ))
    (hd3_lt : (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4 + 3 < (Dv_f sz : ℤ))
    (s_f : Fin (ns_f sz b)) (sIdxTerm addrTerm : SymTerm)
    (hsIdx : evalIntRV rv env M₀ sIdxTerm = some (s_f : ℤ))
    (haddr : evalIntRV rv env M₀ addrTerm =
      some ((paramInt L 8 .w64 +
        ((s_f : ℤ) * signedBits .w64 (paramInt L 48 .w64) +
         bMemOf L M₀ b * signedBits .w64 (paramInt L 64 .w64) +
         (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) % (seq_f sz b : ℤ)) * signedBits .w64 (paramInt L 40 .w64) +
         (((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) / (seq_f sz b : ℤ)) * signedBits .w64 (paramInt L 56 .w64) +
         ((cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4)) * 4) % 2 ^ 64))
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz))
      (FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) Unit}
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)).Layout = some layout) :
    ∃ view, layout.inputs[0]? = some view ∧ ∃ f_layout, view.f_layout = some f_layout ∧
      ∃ idx, ({ view := 0, indices := [gb_t30, sIdxTerm, gb_t36, gb_t37, gb_t68] } : ViewElem).indicesAtRV rv env M₀ = some idx ∧
      ∃ start, evalIntRV rv env M₀ addrTerm = some start ∧ 0 < 4 ∧
        ∀ j : ℕ, j < 4 → ((view.hasBuffer binding params L ∧
            ∃ p w_t, view.BufferCell params binding L p w_t ∧ 4 * w_t.bytes = 16 ∧ start = (p - j * w_t.bytes) % 2 ^ 64) ∨
          view.shape.InShape (bumpLast idx j)) ∧ ∀ e : Spec.Shape.Index view.shape, e.toInts = bumpLast idx j →
          ∃ p target w_t, eval binding params L M₀ (view.var[e] + f_layout[e]) = some (.pointer p target) ∧
            target.ptxWidth = some w_t ∧ 4 * w_t.bytes = 16 ∧ start = (p - j * w_t.bytes) % 2 ^ 64 ∧
            (4 = 1 ∨ (p - j * w_t.bytes) % 16 = 0 ∧ (∃ f, target = .float f) ∧
              ∃ x : ExtReal 𝕜, (⌞(view.tensor (s_st, i_in))[e]⌟ : Option (SrcValue 𝕜)) = some (.real x)) := by
  set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
  set d0 : ℤ := (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4
  have ⟨ht30, ht36, ht37, _⟩ := gb_eval_t30_t36_t37 (rv := rv) F he (hc.hntid ▸ hg.2.2.2) b hb hrow_lt
  have ⟨_, _, ht68⟩ := gb_eval_t68 hc (rv := rv) F he hg
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by
    by_contra h; have : (seq_f sz b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  obtain ⟨hdiv_nn, hdiv_lt, hrem_nn, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
  let h_f : Fin (H_f sz) := ⟨(row / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(row % (seq_f sz b : ℤ)).toNat, by omega⟩
  have hhf : (h_f : ℤ) = row / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  have hif : (i_f : ℤ) = row % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  have F' : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) := by
    rw [hBM, hBK, hMS]; exact F
  refine finish_oaccum_read_nv cfg F' hlay
    (r := { site := 0, loop := none, guard := .const 1, addr := addrTerm, bytes := 16, lift := .memory })
    (elem := { view := 0, indices := [gb_t30, sIdxTerm, gb_t36, gb_t37, gb_t68] })
    rfl rfl b s_f h_f i_f (col := d0)
    ⟨(cid.y : ℤ) * 16 + ((t % 16 : ℕ) : ℤ), by dsimp only [d0]; ring⟩ (by dsimp only [d0]; omega) hd3_lt ?_ ?_
  · rw [hhf, hif]; exact haddr
  · simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, hsIdx, ht36, ht37, ht68, hhf, hif,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]; rfl

theorem gb_oaccum_unroll_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (sVal : ℕ) (hsVal : sVal < 3)
    (hr_loop : r.loop = none) (hr_bytes : r.bytes = 16)
    (hr_guard : r.guard = if sVal = 2 then
        .app2 (.pbin .and) gb_t14 (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t13 (.const 3)) gb_t53))
      else gb_t55)
    (hr_addr : r.addr = match sVal with
      | 0 => .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64)) (.app2 (.shl ⟨.b, .w64⟩) gb_oa_base (.const 2))
      | 1 => gb_oa_s1
      | _ => .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64)) gb_oa_s2_off)
    (hr_lift : r.lift = .elems { view := 0, indices := [gb_t30, .const (sVal : ℤ), gb_t36, gb_t37, gb_t68] } 4) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  unfold StructuralSummary.ReadEventLandsRV; rw [hr_lift]; intro cid t hg; rw [hr_loop]
  refine ⟨trivial, fun iter hit hgd layout hlay => ?_⟩
  subst hit; dsimp only [LoopSummary.envAt] at hgd ⊢; rw [hr_guard] at hgd
  have hte := envAgrees_threadEnv L cid t
  rcases (by omega : sVal = 0 ∨ sVal = 1 ∨ sVal = 2) with rfl | rfl | rfl
  · simp only [show (0 : ℕ) ≠ 2 by decide, ↓reduceIte] at hgd
    have ⟨h14, h54⟩ := holdsInRV_pbin_and_elim hgd
    obtain ⟨b, hb, hns2, hrow_lt, hd3_lt, _, _, ht51, ht52, ht58⟩ := gb_eval_t55_elim hc F hte hg hcuts h14 h54
    let s_f : Fin (ns_f sz b) := ⟨0, by omega⟩
    have hbase := gb_eval_oa_base hc (rv := rv) F hte hg hcuts b hb hrow_lt ht51 ht52 ht58
    rw [hr_bytes]; refine gb_oaccum_finish cfg hBM hBK hMS hc F hte hg b hb hrow_lt hd3_lt s_f (.const 0) _ rfl ?_ hlay
    rw [hr_addr]; change evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64)) (.app2 (.shl ⟨.b, .w64⟩) gb_oa_base (.const 2))) = _
    have h2 := evalIntRV_add64 (bas := .s) (evalIntRV_env_param hte M₀ F.hload_8) (evalIntRV_shl64 (bas := .b) (k := 2) hbase (evalIntRV_const _ _ _ 2) (by decide))
    rw [h2, Option.some.injEq]; simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
    congr 1; dsimp only [s_f]; ring
  · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hgd
    have ⟨h14, h54⟩ := holdsInRV_pbin_and_elim hgd
    obtain ⟨b, hb, hns2, hrow_lt, hd3_lt, _, _, ht51, ht52, ht58⟩ := gb_eval_t55_elim hc F hte hg hcuts h14 h54
    let s_f : Fin (ns_f sz b) := ⟨1, by omega⟩
    have hbase := gb_eval_oa_base hc (rv := rv) F hte hg hcuts b hb hrow_lt ht51 ht52 ht58
    rw [hr_bytes]; refine gb_oaccum_finish cfg hBM hBK hMS hc F hte hg b hb hrow_lt hd3_lt s_f (.const 1) _ rfl ?_ hlay
    rw [hr_addr]; change evalIntRV rv (threadEnv L cid t) M₀ gb_oa_s1 = _; dsimp only [gb_oa_s1]
    have h1 := evalIntRV_add64 (bas := .s) hbase (evalIntRV_env_param hte M₀ F.hload_48)
    have h3 := evalIntRV_add64 (bas := .s) (evalIntRV_env_param hte M₀ F.hload_8) (evalIntRV_shl64 (bas := .b) (k := 2) h1 (evalIntRV_const _ _ _ 2) (by decide))
    rw [h3, Option.some.injEq]
    obtain ⟨k48, hk48⟩ := signedBits_w64_exists (paramInt L 48 .w64)
    set s48 := signedBits .w64 (paramInt L 48 .w64)
    simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k48 * 4, ?_⟩)
    change paramInt L 48 .w64 = s48 + k48 * 2 ^ 64 at hk48
    rw [hk48]; dsimp only [s_f]; ring
  · simp only [↓reduceIte] at hgd
    have ⟨h14, hnot_or⟩ := holdsInRV_pbin_and_elim hgd
    obtain ⟨b, hb, _, _, _, _, _⟩ := gb_eval_t14_elim hc F hte hg hcuts h14
    have ht13 := gb_eval_t13 hc (rv := rv) F hte hg hcuts b hb; have hns_lt := F.hns_lt b
    have hlt3 := evalIntRV_setp_s32 (c := .lt) ht13 (evalIntRV_const _ _ _ 3)
    simp only [toSigned_w32_of_lt (by omega : (ns_f sz b : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (by norm_num : (3 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hlt3
    have hns3 : 3 ≤ (ns_f sz b : ℤ) := by
      by_contra hlt
      have h1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t13 (.const 3)) = some 1 := by
        simpa [show (ns_f sz b : ℤ) < 3 by omega] using hlt3
      rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_left h1)] at hnot_or; omega
    have h54 : HoldsInRV rv (threadEnv L cid t) M₀ gb_t54 :=
      holdsInRV_pnot_or_elim_right hnot_or (fun _ h => evalRunVal_pbin_or_01 h)
    obtain ⟨b', hb', _, hrow_lt, hd3_lt, _, _, ht51, ht52, ht58⟩ := gb_eval_t55_elim hc F hte hg hcuts h14 h54
    have : b' = b := Fin.ext (by omega); subst this
    let s_f : Fin (ns_f sz b') := ⟨2, by omega⟩
    have hbase := gb_eval_oa_base hc (rv := rv) F hte hg hcuts b' hb' hrow_lt ht51 ht52 ht58
    rw [hr_bytes]; refine gb_oaccum_finish cfg hBM hBK hMS hc F hte hg b' hb' hrow_lt hd3_lt s_f (.const 2) _ rfl ?_ hlay
    rw [hr_addr]; change evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64)) gb_oa_s2_off) = _; dsimp only [gb_oa_s2_off]
    have hs1 := evalIntRV_shl64 (rv := rv) (bas := .b) (k := 1) (evalIntRV_env_param hte M₀ F.hload_48) (evalIntRV_const _ _ _ 1) (by decide)
    have h3 := evalIntRV_add64 (bas := .s) (evalIntRV_env_param hte M₀ F.hload_8)
      (evalIntRV_shl64 (bas := .b) (k := 2) (evalIntRV_add64 (bas := .s) hbase hs1) (evalIntRV_const _ _ _ 2) (by decide))
    rw [h3, Option.some.injEq]
    obtain ⟨k48, hk48⟩ := signedBits_w64_exists (paramInt L 48 .w64)
    set s48 := signedBits .w64 (paramInt L 48 .w64)
    simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k48 * 8, ?_⟩)
    change paramInt L 48 .w64 = s48 + k48 * 2 ^ 64 at hk48
    rw [hk48]; dsimp only [s_f]; ring

private theorem gb_eval_main_trips_and_hold {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {cid : Dim3} {t : Nat}
    (hg : InGrid L summary.ntid cid t) (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hent : HoldsInRV rv (threadEnv L cid t) M₀ gb_main_entry) :
    let cta := (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 +
      ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64)
    let v := rv.cuts 687 cta t
    evalIntRV rv (threadEnv L cid t) M₀ gb_mvi = some v ∧ 3 ≤ v ∧ v < 256 ∧
    evalIntRV rv (threadEnv L cid t) M₀ gb_main_trips = some ((v + 1) / 4) ∧
    HoldsInRV rv (threadEnv L cid t) M₀ gb_main_th := by
  have ⟨hge0, hge3_g⟩ := holdsInRV_pbin_and_elim hent
  have ⟨h14, hge0_g⟩ := holdsInRV_pbin_and_elim hge0
  have ht14_1 : evalIntRV rv (threadEnv L cid t) M₀ gb_t14 = some 1 := by unfold HoldsInRV at h14; rw [evalIntRV, h14]
  obtain ⟨hv, hv0, hv32, _, hv256, _⟩ := gb_eval_mvi_range hc (envAgrees_threadEnv L cid t) hg hcuts ht14_1
  set v := rv.cuts 687 _ t
  have hlt0 := evalIntRV_setp_s32 (c := .lt) hv (evalIntRV_const _ _ _ 0)
  simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hlt0
  rw [holdsInRV_pnot_iff hlt0] at hge0_g
  have hv_s0 : 0 ≤ toSigned .w32 v := by split_ifs at hge0_g <;> omega
  have hv_lt31 : v < 2 ^ 31 := by by_contra h; rw [toSigned_w32_of_ge (by omega)] at hv_s0; omega
  rw [toSigned_w32_of_lt hv_lt31] at hv256 hv_s0
  have hlt3 := evalIntRV_setp_u32 (c := .lt) hv (evalIntRV_const _ _ _ 3)
  simp only [Cmp.eval, decide_eq_true_eq] at hlt3
  dsimp only [gb_mvi_lt3] at hge3_g; rw [holdsInRV_pnot_iff hlt3] at hge3_g
  have hv3 : 3 ≤ v := by split_ifs at hge3_g <;> omega
  have hp1 : evalIntRV rv (threadEnv L cid t) M₀ gb_mvi_p1 = some (v + 1) :=
    evalIntRV_add32_exact (bas := .s) hv (evalIntRV_const _ _ _ 1) (by omega) (by omega)
  have hrem4 : evalIntRV rv (threadEnv L cid t) M₀ gb_mvi_rem4 = some ((v + 1) % 4) := by
    dsimp only [gb_mvi_rem4]
    have ha := evalIntRV_and32 (bas := .b) hp1 (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
    have hmod : ((v + 1).toNat &&& (3 : ℤ).toNat) = (v + 1).toNat % 4 := by
      have : ∀ n : Fin 257, (n.val &&& 3) = n.val % 4 := by decide
      simpa using this ⟨(v + 1).toNat, by omega⟩
    rw [hmod] at ha; rw [ha, Option.some.injEq]; omega
  set q : ℤ := (v + 1) / 4
  have hn : evalIntRV rv (threadEnv L cid t) M₀ gb_main_n = some (4 * q - 4) := by
    have hsub := evalIntRV_sub32_exact (bas := .s) hp1 hrem4 (by omega) (by omega)
    have hadd := evalIntRV_add32 (bas := .s) hsub (evalIntRV_const _ _ _ 4294967292)
    have hmod : ((v + 1 - (v + 1) % 4 + 4294967292) % 2 ^ 32) = 4 * q - 4 := by omega
    rw [hmod] at hadd; exact evalIntRV_cvt_s32_64 (ds := false) hadd (by omega) (by omega)
  have hq : evalIntRV rv (threadEnv L cid t) M₀ gb_main_q = some (q - 1) := by
    dsimp only [gb_main_q]
    have h := evalIntRV_div_s64 hn (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have htr : evalIntRV rv (threadEnv L cid t) M₀ gb_main_trips = some q := by
    dsimp only [gb_main_trips]
    have h := evalIntRV_add64_exact (bas := .s) hq (evalIntRV_const _ _ _ 1) (by omega) (by omega)
    rw [h, Option.some.injEq]; omega
  have hth : HoldsInRV rv (threadEnv L cid t) M₀ gb_main_th := by
    dsimp only [gb_main_th]
    have hg0 := evalIntRV_setp_s64 (c := .ge) hn (evalIntRV_const _ _ _ 0)
    simp only [toSigned_w64_of_lt (by omega : 4 * q - 4 < 2 ^ 63), toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63),
      Cmp.eval, decide_eq_true_eq, show (4 * q - 4 ≥ 0) by omega, ↓reduceIte] at hg0
    have hrm := evalIntRV_rem_s64 hn (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num) (by norm_num)
    have hrm0 : (4 * q - 4) % 4 = 0 := by omega
    rw [hrm0] at hrm
    have heq0 := evalIntRV_setp_s64 (c := .eq) hrm (evalIntRV_const _ _ _ 0)
    simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, decide_eq_true_eq, ↓reduceIte] at heq0
    have hadd := evalIntRV_add64 (bas := .s) hn (evalIntRV_mulLo64 (bas := .s) (evalIntRV_const _ _ _ (-4)) hq)
    have hadd0 : (4 * q - 4 + (-4) * (q - 1) % 2 ^ 64) % 2 ^ 64 = 0 := by
      rw [Int.add_emod_emod]; have : 4 * q - 4 + (-4) * (q - 1) = 0 := by ring
      rw [this]; rfl
    rw [hadd0] at hadd
    have hge_m := evalIntRV_setp_s64 (c := .ge) hadd (evalIntRV_const _ _ _ (-2147483648))
    have hsm : toSigned .w64 (-2147483648) = -2147483648 := by unfold toSigned Width.bits; norm_num
    simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), hsm, Cmp.eval, decide_eq_true_eq,
      show (0 : ℤ) ≥ -2147483648 by norm_num, ↓reduceIte] at hge_m
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hg0 heq0) hge_m)).mpr rfl
  exact ⟨hv, hv3, hv256, htr, hth⟩

theorem gb_oaccum_main_loop_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (off : ℕ) (hoff : off < 4)
    (hr_loop : r.loop = some gb_main_loop) (hr_bytes : r.bytes = 16)
    (hr_guard : r.guard = .app2 (.pbin .and) gb_main_entry
      (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .gt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_iter4 (.const ((3 + off : ℕ) : ℤ))) gb_mvi) gb_t53)))
    (hr_addr : r.addr = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64))
      (.app2 (.shl ⟨.b, .w64⟩)
        (.app2 (.ibin .add ⟨.s, .w64⟩) gb_oa_base
          (.app2 (.ibin .mulLo ⟨.s, .w64⟩) (.var (.param 48 .w64))
            (.app1 (.cvt true .w32 true .w64 .w64) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_iter4 (.const ((3 + off : ℕ) : ℤ))))))
        (.const 2)))
    (hr_lift : r.lift = .elems { view := 0, indices := [gb_t30, .app2 (.ibin .add ⟨.s, .w64⟩) (.const ((3 + off : ℕ) : ℤ)) gb_iter4_64, gb_t36, gb_t37, gb_t68] } 4) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  unfold StructuralSummary.ReadEventLandsRV; rw [hr_lift]; intro cid t hg; rw [hr_loop]
  constructor
  · intro hent; exact (gb_eval_main_trips_and_hold hc hg hcuts hent).2.2.2.2
  · intro iter hit; dsimp only; intro hgd layout hlay
    obtain ⟨ntrips, htrips_e, hiter_lt⟩ := hit
    rw [hr_guard] at hgd
    have ⟨h157_e, hnot_or⟩ := holdsInRV_pbin_and_elim hgd
    have h14_e := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h157_e).1).1
    have hea := envAgrees_envAt L cid t (some gb_main_loop) iter
    have h54_e : HoldsInRV rv (LoopSummary.envAt (some gb_main_loop) (threadEnv L cid t) iter) M₀ gb_t54 :=
      holdsInRV_pnot_or_elim_right hnot_or (fun _ h => evalRunVal_pbin_or_01 h)
    obtain ⟨b, hb, _, hrow_lt, hd3_lt, _, _, ht51, ht52, ht58⟩ := gb_eval_t55_elim hc F hea hg hcuts h14_e h54_e
    have h157_t : HoldsInRV rv (threadEnv L cid t) M₀ gb_main_entry :=
      (holdsInRV_envAt_of_noIter (env := threadEnv L cid t) (by decide)).mp h157_e
    have h14_t := (holdsInRV_pbin_and_elim (holdsInRV_pbin_and_elim h157_t).1).1
    have ht14_t1 : evalIntRV rv (threadEnv L cid t) M₀ gb_t14 = some 1 := by unfold HoldsInRV at h14_t; rw [evalIntRV, h14_t]
    obtain ⟨hmvi_t, hmvi3, hmvi256, htrips_eq, _⟩ := gb_eval_main_trips_and_hold hc hg hcuts h157_t
    obtain ⟨v', hv', _, _, _, _, hv'_ns⟩ := gb_eval_mvi_of_cuts hc F (envAgrees_threadEnv L cid t) hg hcuts b hb ht14_t1 hrow_lt
    rw [hmvi_t, Option.some.injEq] at hv'; subst hv'
    rw [toSigned_w32_of_lt (by omega)] at hv'_ns
    dsimp only [gb_main_loop] at htrips_e
    rw [htrips_eq, Option.some.injEq] at htrips_e; subst htrips_e
    set cta := (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 + ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64)
    set mvi := rv.cuts 687 cta t
    have hmvi_e : evalIntRV rv (LoopSummary.envAt (some gb_main_loop) (threadEnv L cid t) iter) M₀ gb_mvi = some mvi :=
      evalIntRV_cutValue (gb_eval_t1 hea) (evalIntRV_env_tid hea)
    have hiter_e : evalIntRV rv (LoopSummary.envAt (some gb_main_loop) (threadEnv L cid t) iter) M₀ (.var (.iter 0)) = some (iter : ℤ) := evalIntRV_iter_envAt
    have ht158_e : evalIntRV rv (LoopSummary.envAt (some gb_main_loop) (threadEnv L cid t) iter) M₀ gb_iter4 = some ((iter : ℤ) * 4) :=
      evalIntRV_mulLo32_exact (bas := .s) hiter_e (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hsOff_e := evalIntRV_add32_exact (bas := .s) ht158_e (evalIntRV_const _ _ _ ((3 + off : ℕ) : ℤ)) (by omega) (by omega)
    have hgt_e := evalIntRV_setp_s32 (c := .gt) hsOff_e hmvi_e
    simp only [toSigned_w32_of_lt (by omega : (iter : ℤ) * 4 + (3 + off : ℕ) < 2 ^ 31),
      toSigned_w32_of_lt (by omega : mvi < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hgt_e
    have hs_le_mvi : (iter : ℤ) * 4 + (3 + off : ℕ) ≤ mvi := by
      by_contra hgt
      have h1 : evalIntRV rv (LoopSummary.envAt (some gb_main_loop) (threadEnv L cid t) iter) M₀
          (.app2 (.setp .gt ⟨.s, .w32⟩) (.app2 (.ibin .add ⟨.s, .w32⟩) gb_iter4 (.const ((3 + off : ℕ) : ℤ))) gb_mvi) = some 1 := by
        rw [hgt_e, if_pos (by omega)]
      rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_left h1)] at hnot_or; omega
    let s_f : Fin (ns_f sz b) := ⟨iter * 4 + (3 + off), by omega⟩
    have ht169_e : evalIntRV rv (LoopSummary.envAt (some gb_main_loop) (threadEnv L cid t) iter) M₀ gb_iter4_64 = some ((iter : ℤ) * 4) :=
      evalIntRV_mulLo64_exact (bas := .s) (evalIntRV_cvt_s32_64 (ds := false) hiter_e (by omega) (by omega))
        (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hsIdx_e : evalIntRV rv (LoopSummary.envAt (some gb_main_loop) (threadEnv L cid t) iter) M₀
        (.app2 (.ibin .add ⟨.s, .w64⟩) (.const ((3 + off : ℕ) : ℤ)) gb_iter4_64) = some (s_f : ℤ) := by
      have ha := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ ((3 + off : ℕ) : ℤ)) ht169_e (by omega) (by omega)
      rw [ha, Option.some.injEq]; dsimp only [s_f]; omega
    have hbase := gb_eval_oa_base hc (rv := rv) F hea hg hcuts b hb hrow_lt ht51 ht52 ht58
    rw [hr_bytes]; refine gb_oaccum_finish cfg hBM hBK hMS hc F hea hg b hb hrow_lt hd3_lt s_f _ _ hsIdx_e ?_ hlay
    rw [hr_addr]
    have hs_c := evalIntRV_cvt_s32_64 (ds := true) hsOff_e (by omega) (by omega)
    have h3 := evalIntRV_add64 (bas := .s) (evalIntRV_env_param hea M₀ F.hload_8)
      (evalIntRV_shl64 (bas := .b) (k := 2)
        (evalIntRV_add64 (bas := .s) hbase (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param hea M₀ F.hload_48) hs_c))
        (evalIntRV_const _ _ _ 2) (by decide))
    rw [h3, Option.some.injEq]
    have hs_eq : (s_f : ℤ) = (iter : ℤ) * 4 + (3 + off : ℕ) := by dsimp only [s_f]; push_cast; ring
    rw [hs_eq]
    obtain ⟨k48, hk48⟩ := signedBits_w64_exists (paramInt L 48 .w64)
    set s48 := signedBits .w64 (paramInt L 48 .w64)
    simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
    refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k48 * ((iter : ℤ) * 4 + (3 + off : ℕ)) * 4, ?_⟩)
    change paramInt L 48 .w64 = s48 + k48 * 2 ^ 64 at hk48
    rw [hk48]; ring

theorem gb_oaccum_rem_loop_lands {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {divisibleBy : List (String × ℕ)} {stateViews : StateViews} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz)}
    {i_in : FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)}
    {rv : RunVal 𝕜} {r : ReadEventSummary}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hr_loop : r.loop = some gb_rem_loop) (hr_bytes : r.bytes = 16)
    (hr_guard : r.guard = gb_rem_guard)
    (hr_addr : r.addr = .app2 (.ibin .add ⟨.s, .w64⟩) (.var (.param 8 .w64)) gb_rem_addr_off)
    (hr_lift : r.lift = .elems { view := 0, indices := [gb_t30,
      .app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) gb_rem_s4) (.var (.iter 0)), gb_t36, gb_t37, gb_t68] } 4) :
    summary.ReadEventLandsRV (MemSpec.of (fun sz : Sizes => FlashAttnFwdCombine_spec (𝕜 := 𝕜) (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) params binding ⟨256, 1, 1⟩ divisibleBy stateViews)
      L M₀ sz s_st i_in rv r := by
  unfold StructuralSummary.ReadEventLandsRV; rw [hr_lift]; intro cid t hg; rw [hr_loop]
  constructor
  · intro hent
    have ⟨hge0, hne0_g⟩ := holdsInRV_pbin_and_elim hent
    have ⟨h14, hge0_g⟩ := holdsInRV_pbin_and_elim hge0
    have hte := envAgrees_threadEnv L cid t
    have ht14_1 : evalIntRV rv (threadEnv L cid t) M₀ gb_t14 = some 1 := by unfold HoldsInRV at h14; rw [evalIntRV, h14]
    obtain ⟨hmvi_t, hv0, hv32, _, _, _⟩ := gb_eval_mvi_range hc hte hg hcuts ht14_1
    set v := rv.cuts 687 _ t
    have hlt0 := evalIntRV_setp_s32 (c := .lt) hmvi_t (evalIntRV_const _ _ _ 0)
    simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hlt0
    rw [holdsInRV_pnot_iff hlt0] at hge0_g
    have hv_s0 : 0 ≤ toSigned .w32 v := by split_ifs at hge0_g <;> omega
    have hv_lt31 : v < 2 ^ 31 := by by_contra h; rw [toSigned_w32_of_ge (by omega)] at hv_s0; omega
    have hp1 := evalIntRV_add32 (bas := .s) hmvi_t (evalIntRV_const _ _ _ 1)
    have hrem4 := evalIntRV_and32 (bas := .b) hp1 (evalIntRV_const _ _ _ 3)
      (Int.emod_nonneg _ (by norm_num)) (Int.emod_lt_of_pos _ (by norm_num)) (by norm_num) (by norm_num)
    rw [show (3 : ℤ).toNat = 3 from rfl] at hrem4
    set rem : ℕ := ((v + 1) % 2 ^ 32).toNat &&& 3
    have hrem_lt4 : rem < 4 := lt_of_le_of_lt Nat.and_le_right (by omega)
    have heq0 := evalIntRV_setp_s32 (c := .eq) hrem4 (evalIntRV_const _ _ _ 0)
    simp only [toSigned_w32_of_lt (by omega : (rem : ℤ) < 2 ^ 31), toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
      Cmp.eval, decide_eq_true_eq] at heq0
    dsimp only [gb_mvi_rem4, gb_mvi_p1] at hne0_g
    rw [holdsInRV_pnot_iff heq0] at hne0_g
    have hrem_pos : 1 ≤ rem := by split_ifs at hne0_g <;> omega
    have hn : evalIntRV rv (threadEnv L cid t) M₀ gb_rem_n = some ((rem : ℤ) - 1) := by
      dsimp only [gb_rem_n, gb_mvi_rem4, gb_mvi_p1]
      have ha := evalIntRV_add32 (bas := .s) hrem4 (evalIntRV_const _ _ _ 4294967295)
      have hmod : ((rem : ℤ) + 4294967295) % 2 ^ 32 = (rem : ℤ) - 1 := by omega
      rw [hmod] at ha; exact evalIntRV_cvt_s32_64 (ds := false) ha (by omega) (by omega)
    dsimp only [gb_rem_loop, gb_rem_th]
    have hg0 := evalIntRV_setp_s64 (c := .ge) hn (evalIntRV_const _ _ _ 0)
    simp only [toSigned_w64_of_lt (by omega : (rem : ℤ) - 1 < 2 ^ 63), toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63),
      Cmp.eval, decide_eq_true_eq, show ((rem : ℤ) - 1 ≥ 0) by omega, ↓reduceIte] at hg0
    have hrm1 := evalIntRV_rem_s64 hn (evalIntRV_const _ _ _ 1) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [Int.emod_one] at hrm1
    have heq1 := evalIntRV_setp_s64 (c := .eq) hrm1 (evalIntRV_const _ _ _ 0)
    simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), Cmp.eval, decide_eq_true_eq, ↓reduceIte] at heq1
    have hadd := evalIntRV_add64 (bas := .s) hn (evalIntRV_mulLo64 (bas := .s) (evalIntRV_const _ _ _ (-1)) hn)
    have hadd0 : ((rem : ℤ) - 1 + (-1) * ((rem : ℤ) - 1) % 2 ^ 64) % 2 ^ 64 = 0 := by
      rw [Int.add_emod_emod]; have : (rem : ℤ) - 1 + (-1) * ((rem : ℤ) - 1) = 0 := by ring
      rw [this]; rfl
    rw [hadd0] at hadd
    have hge_m := evalIntRV_setp_s64 (c := .ge) hadd (evalIntRV_const _ _ _ (-2147483648))
    have hsm : toSigned .w64 (-2147483648) = -2147483648 := by unfold toSigned Width.bits; norm_num
    simp only [toSigned_w64_of_lt (by norm_num : (0 : ℤ) < 2 ^ 63), hsm, Cmp.eval, decide_eq_true_eq,
      show (0 : ℤ) ≥ -2147483648 by norm_num, ↓reduceIte] at hge_m
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hg0 heq1) hge_m)).mpr rfl
  · intro iter hit; dsimp only; intro hgd layout hlay
    obtain ⟨ntrips, htrips_e, hiter_lt⟩ := hit
    rw [hr_guard] at hgd; dsimp only [gb_rem_guard] at hgd
    have ⟨h176_e, hrest⟩ := holdsInRV_pbin_and_elim hgd
    have ⟨hgt_e, h54_e⟩ := holdsInRV_pbin_and_elim hrest
    have ⟨h155_e, hne0_e⟩ := holdsInRV_pbin_and_elim h176_e
    have ⟨h14_e, hge0_e⟩ := holdsInRV_pbin_and_elim h155_e
    have hea := envAgrees_envAt L cid t (some gb_rem_loop) iter
    have hte := envAgrees_threadEnv L cid t
    obtain ⟨b, hb, _, hrow_lt, hd3_lt, _, _, ht51, ht52, ht58⟩ := gb_eval_t55_elim hc F hea hg hcuts h14_e h54_e
    have ht14_t1 : evalIntRV rv (threadEnv L cid t) M₀ gb_t14 = some 1 := by
      have h14_t : HoldsInRV rv (threadEnv L cid t) M₀ gb_t14 :=
        (holdsInRV_envAt_of_noIter (env := threadEnv L cid t) (by decide)).mp h14_e
      unfold HoldsInRV at h14_t; rw [evalIntRV, h14_t]
    obtain ⟨mvi, hmvi_e, hmvi0, hmvi32, hmvi_m1, hmvi256, hmvi_ns⟩ := gb_eval_mvi_of_cuts hc F hea hg hcuts b hb ht14_t1 hrow_lt
    have hmvi_t : evalIntRV rv (threadEnv L cid t) M₀ gb_mvi = some mvi := by
      dsimp only [gb_mvi] at hmvi_e ⊢
      rw [evalIntRV_cutValue (gb_eval_t1 hea) (evalIntRV_env_tid hea)] at hmvi_e
      rw [evalIntRV_cutValue (gb_eval_t1 hte) (evalIntRV_env_tid hte)]; exact hmvi_e
    have hlt0 := evalIntRV_setp_s32 (c := .lt) hmvi_e (evalIntRV_const _ _ _ 0)
    simp only [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval, decide_eq_true_eq] at hlt0
    rw [holdsInRV_pnot_iff hlt0] at hge0_e
    have hmvi_s0 : 0 ≤ toSigned .w32 mvi := by split_ifs at hge0_e <;> omega
    have hmvi_lt31 : mvi < 2 ^ 31 := by by_contra h; rw [toSigned_w32_of_ge (by omega)] at hmvi_s0; omega
    rw [toSigned_w32_of_lt hmvi_lt31] at hmvi_m1 hmvi256 hmvi_ns hmvi_s0
    let envR := LoopSummary.envAt (some gb_rem_loop) (threadEnv L cid t) iter
    have hp1_e : evalIntRV rv envR M₀ gb_mvi_p1 = some (mvi + 1) :=
      evalIntRV_add32_exact (bas := .s) hmvi_e (evalIntRV_const _ _ _ 1) (by omega) (by omega)
    have hrem4_e : evalIntRV rv envR M₀ gb_mvi_rem4 = some ((mvi + 1) % 4) := by
      dsimp only [gb_mvi_rem4]
      have ha := evalIntRV_and32 (bas := .b) hp1_e (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
      have hmod : ((mvi + 1).toNat &&& (3 : ℤ).toNat) = (mvi + 1).toNat % 4 := by
        have : ∀ n : Fin 257, (n.val &&& 3) = n.val % 4 := by decide
        simpa using this ⟨(mvi + 1).toNat, by omega⟩
      rw [hmod] at ha; rw [ha, Option.some.injEq]; omega
    have hrem_ne0 : (mvi + 1) % 4 ≠ 0 := by
      have heq := evalIntRV_setp_s32 (c := .eq) hrem4_e (evalIntRV_const _ _ _ 0)
      simp only [toSigned_w32_of_lt (by omega : (mvi + 1) % 4 < 2 ^ 31), toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
        Cmp.eval, decide_eq_true_eq] at heq
      rw [holdsInRV_pnot_iff heq] at hne0_e; split_ifs at hne0_e <;> omega
    have hp1_t : evalIntRV rv (threadEnv L cid t) M₀ gb_mvi_p1 = some (mvi + 1) :=
      evalIntRV_add32_exact (bas := .s) hmvi_t (evalIntRV_const _ _ _ 1) (by omega) (by omega)
    have hrem4_t : evalIntRV rv (threadEnv L cid t) M₀ gb_mvi_rem4 = some ((mvi + 1) % 4) := by
      dsimp only [gb_mvi_rem4]
      have ha := evalIntRV_and32 (bas := .b) hp1_t (evalIntRV_const _ _ _ 3) (by omega) (by omega) (by norm_num) (by norm_num)
      have hmod : ((mvi + 1).toNat &&& (3 : ℤ).toNat) = (mvi + 1).toNat % 4 := by
        have : ∀ n : Fin 257, (n.val &&& 3) = n.val % 4 := by decide
        simpa using this ⟨(mvi + 1).toNat, by omega⟩
      rw [hmod] at ha; rw [ha, Option.some.injEq]; omega
    have hn_t : evalIntRV rv (threadEnv L cid t) M₀ gb_rem_n = some ((mvi + 1) % 4 - 1) := by
      have ha := evalIntRV_add32 (bas := .s) hrem4_t (evalIntRV_const _ _ _ 4294967295)
      have hmod : ((mvi + 1) % 4 + 4294967295) % 2 ^ 32 = (mvi + 1) % 4 - 1 := by omega
      rw [hmod] at ha; exact evalIntRV_cvt_s32_64 (ds := false) ha (by omega) (by omega)
    have htr : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) gb_rem_n (.const 1)) = some ((mvi + 1) % 4) := by
      have ha := evalIntRV_add64_exact (bas := .s) hn_t (evalIntRV_const _ _ _ 1) (by omega) (by omega)
      rw [ha, Option.some.injEq]; omega
    dsimp only [gb_rem_loop] at htrips_e
    rw [htr, Option.some.injEq] at htrips_e; subst htrips_e
    have hiter_e : evalIntRV rv envR M₀ (.var (.iter 0)) = some (iter : ℤ) := evalIntRV_iter_envAt
    have hlt3_e : evalIntRV rv envR M₀ gb_mvi_lt3 = some (if mvi < 3 then 1 else 0) := by
      dsimp only [gb_mvi_lt3]
      simpa [Cmp.eval] using evalIntRV_setp_u32 (c := .lt) hmvi_e (evalIntRV_const _ _ _ 3)
    by_cases hmvi3 : mvi < 3
    · exfalso
      have h156_1 : evalIntRV rv envR M₀ gb_mvi_lt3 = some 1 := by simpa [hmvi3] using hlt3_e
      have hsel0 : evalIntRV rv envR M₀ (.app3 .selp gb_mvi_lt3 (.const 0) gb_rem_base4) = some 0 := by
        rw [evalIntRV, evalRunVal_selp_true h156_1]; rfl
      have hs_e : evalIntRV rv envR M₀ gb_rem_s = some (3 + (iter : ℤ)) := by
        dsimp only [gb_rem_s]
        have ha := evalIntRV_add32_exact (bas := .s) hsel0 (evalIntRV_const _ _ _ 3) (by omega) (by omega)
        have h2 := evalIntRV_add64_exact (bas := .s) (evalIntRV_cvt_s32_64 (ds := true) ha (by omega) (by omega)) hiter_e (by omega) (by omega)
        rw [h2, Option.some.injEq]; omega
      have hgt := evalIntRV_setp_s32 (c := .gt) (evalIntRV_cvt_u64_u32 hs_e (by omega) (by omega)) hmvi_e
      simp only [toSigned_w32_of_lt (by omega : 3 + (iter : ℤ) < 2 ^ 31), toSigned_w32_of_lt (by omega : mvi < 2 ^ 31),
        Cmp.eval, decide_eq_true_eq, show 3 + (iter : ℤ) > mvi by omega, ↓reduceIte] at hgt
      rw [holdsInRV_pnot_iff hgt] at hgt_e; omega
    · have h156_0 : evalIntRV rv envR M₀ gb_mvi_lt3 = some 0 := by simpa [hmvi3] using hlt3_e
      set q : ℤ := (mvi + 1) / 4
      have hn_e : evalIntRV rv envR M₀ gb_main_n = some (4 * q - 4) := by
        have hsub := evalIntRV_sub32_exact (bas := .s) hp1_e hrem4_e (by omega) (by omega)
        have hadd := evalIntRV_add32 (bas := .s) hsub (evalIntRV_const _ _ _ 4294967292)
        have hmod : ((mvi + 1 - (mvi + 1) % 4 + 4294967292) % 2 ^ 32) = 4 * q - 4 := by omega
        rw [hmod] at hadd; exact evalIntRV_cvt_s32_64 (ds := false) hadd (by omega) (by omega)
      have hq_e : evalIntRV rv envR M₀ gb_main_q = some (q - 1) := by
        dsimp only [gb_main_q]
        have h := evalIntRV_div_s64 hn_e (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num) (by norm_num)
        rw [h, Option.some.injEq]; omega
      have htr_e : evalIntRV rv envR M₀ gb_main_trips = some q := by
        dsimp only [gb_main_trips]
        have h := evalIntRV_add64_exact (bas := .s) hq_e (evalIntRV_const _ _ _ 1) (by omega) (by omega)
        rw [h, Option.some.injEq]; omega
      have hb4_e : evalIntRV rv envR M₀ gb_rem_base4 = some (4 * q) := by
        dsimp only [gb_rem_base4]
        have hsub := evalIntRV_sub64 (bas := .b) htr_e (evalIntRV_const _ _ _ 1)
        have hsub' : (q - 1) % 2 ^ 64 = q - 1 := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hsub'] at hsub
        have ha := evalIntRV_add32_exact (bas := .s) (evalIntRV_mulLo32_exact (bas := .s) hsub (evalIntRV_const _ _ _ 4) (by omega) (by omega))
          (evalIntRV_const _ _ _ 4) (by omega) (by omega)
        rw [ha, Option.some.injEq]; omega
      have hsel_b4 : evalIntRV rv envR M₀ (.app3 .selp gb_mvi_lt3 (.const 0) gb_rem_base4) = some (4 * q) := by
        rw [evalIntRV, evalRunVal_selp_false h156_0 (by decide)]; exact hb4_e
      have hs_e : evalIntRV rv envR M₀ gb_rem_s = some (4 * q + 3 + (iter : ℤ)) :=
        evalIntRV_add64_exact (bas := .s)
          (evalIntRV_cvt_s32_64 (ds := true) (evalIntRV_add32_exact (bas := .s) hsel_b4 (evalIntRV_const _ _ _ 3) (by omega) (by omega)) (by omega) (by omega))
          hiter_e (by omega) (by omega)
      have hgt := evalIntRV_setp_s32 (c := .gt) (evalIntRV_cvt_u64_u32 hs_e (by omega) (by omega)) hmvi_e
      simp only [toSigned_w32_of_lt (by omega : 4 * q + 3 + (iter : ℤ) < 2 ^ 31), toSigned_w32_of_lt (by omega : mvi < 2 ^ 31),
        Cmp.eval, decide_eq_true_eq] at hgt
      rw [holdsInRV_pnot_iff hgt] at hgt_e
      have hs_le : 4 * q + 3 + (iter : ℤ) ≤ mvi := by split_ifs at hgt_e <;> omega
      let s_f : Fin (ns_f sz b) := ⟨(4 * q + 3 + (iter : ℤ)).toNat, by omega⟩
      have hs4_e : evalIntRV rv envR M₀ gb_rem_s4 = some (4 * q) := by
        dsimp only [gb_rem_s4]
        have h1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ 1) hq_e (by omega) (by omega)
        have hsel : evalIntRV rv envR M₀ (.app3 .selp gb_mvi_lt3 (.const 0) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 1) gb_main_q)) = some q := by
          rw [evalIntRV, evalRunVal_selp_false h156_0 (by decide), ← evalIntRV, h1, Option.some.injEq]; omega
        have hm := evalIntRV_mulLo64_exact (bas := .s) hsel (evalIntRV_const _ _ _ 4) (by omega) (by omega)
        rw [hm, Option.some.injEq]; omega
      have hsIdx_e : evalIntRV rv envR M₀ (.app2 (.ibin .add ⟨.s, .w64⟩) (.app2 (.ibin .add ⟨.s, .w64⟩) (.const 3) gb_rem_s4) (.var (.iter 0))) = some (s_f : ℤ) := by
        have h2 := evalIntRV_add64_exact (bas := .s) (evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ 3) hs4_e (by omega) (by omega)) hiter_e (by omega) (by omega)
        rw [h2, Option.some.injEq]; dsimp only [s_f]; omega
      have hbase := gb_eval_oa_base hc (rv := rv) F hea hg hcuts b hb hrow_lt ht51 ht52 ht58
      rw [hr_bytes]; refine gb_oaccum_finish cfg hBM hBK hMS hc F hea hg b hb hrow_lt hd3_lt s_f _ _ hsIdx_e ?_ hlay
      rw [hr_addr]; dsimp only [gb_rem_addr_off]
      have h3 := evalIntRV_add64 (bas := .s) (evalIntRV_env_param hea M₀ F.hload_8)
        (evalIntRV_shl64 (bas := .b) (k := 2)
          (evalIntRV_add64 (bas := .s) hbase (evalIntRV_mulLo64 (bas := .s) (evalIntRV_env_param hea M₀ F.hload_48) hs_e))
          (evalIntRV_const _ _ _ 2) (by decide))
      rw [h3, Option.some.injEq]
      have hs_eq : (s_f : ℤ) = 4 * q + 3 + (iter : ℤ) := by dsimp only [s_f]; omega
      rw [hs_eq]
      obtain ⟨k48, hk48⟩ := signedBits_w64_exists (paramInt L 48 .w64)
      set s48 := signedBits .w64 (paramInt L 48 .w64)
      simp only [Int.emod_add_emod, Int.add_emod_emod, emod_mul_right_mod, mul_emod_right_mod]
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨k48 * (4 * q + 3 + (iter : ℤ)) * 4, ?_⟩)
      change paramInt L 48 .w64 = s48 + k48 * 2 ^ 64 at hk48
      rw [hk48]; ring

theorem gb_eval_swiz16_addr0 {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalIntRV rv env M₀ gb_swiz16_addr0 = some ((swiz16 t : ℤ) * 4) := by
  have ⟨_, ht17, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) he ht
  have hlt16 : t % 16 < 16 := Nat.mod_lt _ (by decide); have hdiv16 : t / 16 < 16 := by omega
  dsimp only [gb_swiz16_addr0]
  have hshl4 := evalIntRV_shl32_exact (bas := .b) (k := 4) ht17 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
  have hand1 := evalIntRV_and32 (bas := .b) hshl4 (evalIntRV_const _ _ _ 240) (by omega) (by omega) (by norm_num) (by norm_num)
  have hand2 := evalIntRV_and32 (bas := .b) ht20 (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
  have h1_lt : (((((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat &&& (240 : ℤ).toNat)) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have h2_lt : ((((t / 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat)) < 256 := lt_of_le_of_lt Nat.and_le_right (by omega)
  have hor := evalIntRV_or32 (bas := .b) hand1 hand2 (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  have hshr := evalIntRV_shr_u32 (k := 4) hand1 (evalIntRV_const _ _ _ 4) (by decide) (Int.natCast_nonneg _) (by omega)
  have hshr_nat : ((((((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat &&& (240 : ℤ).toNat : ℕ) : ℤ) / ((2 : ℤ) ^ 4)) =
      ((((((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat &&& (240 : ℤ).toNat) >>> 4 : ℕ) : ℤ) := by rw [Nat.shiftRight_eq_div_pow]; norm_cast
  rw [hshr_nat] at hshr
  have h1_lt' : (((((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat &&& (240 : ℤ).toNat : ℕ) : ℤ).toNat < 2 ^ 8 := by simp only [Int.toNat_natCast]; exact h1_lt
  have h2_lt' : ((((t / 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat : ℕ) : ℤ).toNat < 2 ^ 8 := by simp only [Int.toNat_natCast]; exact h2_lt
  have hor_lt : (((((((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat &&& (240 : ℤ).toNat : ℕ) : ℤ).toNat |||
      ((((t / 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat : ℕ) : ℤ).toNat : ℕ) : ℤ) < 2 ^ 32 := by have := Nat.or_lt_two_pow h1_lt' h2_lt'; omega
  have hxor := evalIntRV_xor32 (bas := .b) hor hshr (Int.natCast_nonneg _) hor_lt (Int.natCast_nonneg _) (by rw [Nat.shiftRight_eq_div_pow]; omega)
  have hsw_eq : ((((((((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat &&& (240 : ℤ).toNat : ℕ) : ℤ).toNat |||
      ((((t / 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat : ℕ) : ℤ).toNat : ℕ) : ℤ).toNat ^^^
      ((((((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat &&& (240 : ℤ).toNat) >>> 4 : ℕ) : ℤ).toNat) = swiz16 t := by
    simp only [Int.toNat_natCast]; unfold swiz16
    have h4 : (((t % 16 : ℕ) : ℤ) * 2 ^ 4).toNat = (t % 16) <<< 4 := by rw [Nat.shiftLeft_eq]; omega
    rw [h4]; rfl
  rw [hsw_eq] at hxor
  have hsw_lt := swiz16_lt_256 t ht
  have hshl2 := evalIntRV_shl32_exact (bas := .b) (k := 2) hxor (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
  rw [hshl2, Option.some.injEq]; ring

private theorem gb_max_s32_preserve {rv : RunVal 𝕜} {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜}
    {a b : SymTerm} {va vb ns : ℤ}
    (ha : evalIntRV rv env M₀ a = some va) (hb : evalIntRV rv env M₀ b = some vb)
    (ha_b : -1 ≤ toSigned .w32 va ∧ toSigned .w32 va < 256 ∧ toSigned .w32 va < ns)
    (hb_b : -1 ≤ toSigned .w32 vb ∧ toSigned .w32 vb < 256 ∧ toSigned .w32 vb < ns) :
    ∃ r, evalIntRV rv env M₀ (.app2 (.ibin .max ⟨.s, .w32⟩) a b) = some r ∧
      0 ≤ r ∧ r < 2 ^ 32 ∧ -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < 256 ∧ toSigned .w32 r < ns := by
  have hm := evalIntRV_max_s32 ha hb
  set m := max (toSigned .w32 va) (toSigned .w32 vb)
  have hm_lo : -1 ≤ m := le_trans ha_b.1 (le_max_left _ _)
  have hm_hi : m < 256 := max_lt ha_b.2.1 hb_b.2.1
  have hm_ns : m < ns := max_lt ha_b.2.2 hb_b.2.2
  have hmod : toSigned .w32 (m % 2 ^ 32) = m := by
    by_cases h0 : 0 ≤ m
    · rw [Int.emod_eq_of_lt h0 (by omega)]; exact toSigned_w32_of_lt (by omega)
    · have hm1 : m = -1 := by omega
      rw [hm1]; decide
  exact ⟨m % 2 ^ 32, hm, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num),
    by rw [hmod]; exact hm_lo, by rw [hmod]; exact hm_hi, by rw [hmod]; exact hm_ns⟩

private theorem gb_eval_bcast_tL {rv : RunVal 𝕜} {L : Launch 𝕜} {cid : Dim3} {t : Nat}
    {env : Var → Option (Val 𝕜)} {M₀ : Mem 𝕜} (he : EnvAgrees L cid t env) (ht : t < 256) :
    evalIntRV rv env M₀ gb_bcast_addr = some (((t / 16 : ℕ) : ℤ) * 4 + 16384) ∧
    evalIntRV rv env M₀ gb_bcast_tL = some (((t / 16) * 16 : ℕ) : ℤ) := by
  have ht20 := (gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) he ht).2.2
  have hr : t / 16 < 16 := by omega
  have ht38 : evalIntRV rv env M₀ gb_bcast_addr = some (((t / 16 : ℕ) : ℤ) * 4 + 16384) := by
    dsimp only [gb_bcast_addr]
    have hsh := evalIntRV_shl32_exact (bas := .b) (k := 2) ht20 (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    have ha := evalIntRV_add32_exact (bas := .s) hsh (evalIntRV_const _ _ _ 16384) (by omega) (by omega)
    rw [ha, Option.some.injEq]; ring
  set v : ℕ := ((t / 16) * 4 + 16384) ^^^ 16384
  have hv_lt : v < 65536 := Nat.xor_lt_two_pow (n := 16) (by omega) (by decide)
  have ht39 : evalIntRV rv env M₀ gb_bcast_v = some (v : ℤ) := by
    dsimp only [gb_bcast_v]
    have hx := evalIntRV_xor32 (bas := .u) ht38 (evalIntRV_const _ _ _ 16384) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [hx, Option.some.injEq]; congr 1
  have hsh : ∀ k s : ℕ, k < 32 → s < 8 →
      evalIntRV rv env M₀ (gb_bcast_bit (k : ℤ) (s : ℤ)) = some ((((v >>> k) &&& 1) <<< s : ℕ) : ℤ) := by
    intro k s hk hs
    dsimp only [gb_bcast_bit]
    have h1 := evalIntRV_shr_u32 (k := k) ht39 (evalIntRV_const _ _ _ (k : ℤ)) (le_of_lt hk) (Int.natCast_nonneg _) (by omega)
    have hq : (v : ℤ) / 2 ^ k = ((v >>> k : ℕ) : ℤ) := by rw [Nat.shiftRight_eq_div_pow]; norm_cast
    rw [hq] at h1
    have hvsh_lt : ((v >>> k : ℕ) : ℤ) < 2 ^ 32 := by
      have : v >>> k ≤ v := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      omega
    have h2 := evalIntRV_and32 (bas := .u) h1 (evalIntRV_const _ _ _ 1) (Int.natCast_nonneg _) hvsh_lt (by norm_num) (by norm_num)
    simp only [Int.toNat_natCast] at h2
    have hlt1 : ((v >>> k) &&& 1) < 2 := lt_of_le_of_lt Nat.and_le_right (by omega)
    have hpow : 2 ^ s ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt2 : ((((v >>> k) &&& 1 : ℕ) : ℤ)) * (2 : ℤ) ^ s < 2 ^ 32 := by
      have : ((v >>> k) &&& 1) * 2 ^ s ≤ 1 * 2 ^ 7 := Nat.mul_le_mul (by omega) hpow
      exact_mod_cast (by omega : ((v >>> k) &&& 1) * 2 ^ s < 2 ^ 32)
    have h := evalIntRV_shl32_exact (bas := .u) (k := s) h2 (evalIntRV_const _ _ _ (s : ℤ)) (by omega) (by positivity) hlt2
    rw [h, Option.some.injEq, show (1 : ℤ).toNat = 1 from rfl, Nat.shiftLeft_eq]; push_cast; rfl
  have hlt_s : ∀ k s : ℕ, s < 8 → (((v >>> k) &&& 1) <<< s) < 256 := fun k s hs => by
    have h1 : ((v >>> k) &&& 1) < 2 := lt_of_le_of_lt Nat.and_le_right (by omega)
    rw [Nat.shiftLeft_eq]; have hpow : 2 ^ s ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.mul_le_mul (show ((v >>> k) &&& 1) ≤ 1 by omega) hpow; omega
  have hx1 := evalIntRV_xor32 (bas := .u) (hsh 2 4 (by decide) (by decide)) (hsh 3 5 (by decide) (by decide))
    (Int.natCast_nonneg _) (by have := hlt_s 2 4 (by decide); omega) (Int.natCast_nonneg _) (by have := hlt_s 3 5 (by decide); omega)
  simp only [Int.toNat_natCast] at hx1
  have hx1_lt := Nat.xor_lt_two_pow (n := 8) (hlt_s 2 4 (by decide)) (hlt_s 3 5 (by decide))
  have hx2 := evalIntRV_xor32 (bas := .u) hx1 (hsh 4 6 (by decide) (by decide))
    (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_s 4 6 (by decide); omega)
  simp only [Int.toNat_natCast] at hx2
  have hx2_lt := Nat.xor_lt_two_pow (n := 8) hx1_lt (hlt_s 4 6 (by decide))
  have hx3 := evalIntRV_xor32 (bas := .u) hx2 (hsh 5 7 (by decide) (by decide))
    (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by have := hlt_s 5 7 (by decide); omega)
  simp only [Int.toNat_natCast] at hx3
  have hmvi_eq : ((((((v >>> 2) &&& 1) <<< 4) ^^^ (((v >>> 3) &&& 1) <<< 5)) ^^^ (((v >>> 4) &&& 1) <<< 6)) ^^^
      (((v >>> 5) &&& 1) <<< 7)) = (t / 16) * 16 := mviRow16Inv_eq (t / 16) hr
  rw [hmvi_eq] at hx3; exact ⟨ht38, hx3⟩

theorem gb_cuts_hold_site28 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits) {cl : CutLineSummary}
    (hsite : cl.site = 28) (hw : cl.width = .w32) (hlp : summary.loopAt 28 = none)
    (hraw : cl.rawVals = [.var (.sreg .ctaidZ)]) (hholds : cl.rawHolds = [.const 1]) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg _ iter hit; rw [hsite, hlp] at hit ⊢; subst hit
  have hcz : cid.z < B := by have := hg.2.2.1; rw [F.hgz] at this; exact this
  have hB := F.hB_lt
  refine ⟨fun _ raw hr => ?_, fun h hh => ?_⟩
  · rw [hraw] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rw [hw]; dsimp only [Width.bits]
    exact ⟨cid.z, evalIntRV_env_ctaidZ (envAgrees_threadEnv L cid t), by omega, by omega⟩
  · rw [hholds] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl

theorem gb_cuts_hold_site46 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits) {cl : CutLineSummary}
    (hsite : cl.site = 46) (hw : cl.width = .w32) (hlp : summary.loopAt 46 = none)
    (hraw : cl.rawVals = [.var (.sreg .ctaidX)]) (hholds : cl.rawHolds = [.const 1]) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg _ iter hit; rw [hsite, hlp] at hit ⊢; subst hit
  have hcz : cid.z < B := by have := hg.2.2.1; rw [F.hgz] at this; exact this
  let b : Fin B := ⟨cid.z, hcz⟩
  have hml := F.hmax_idx_lt b; have hgx := F.hgx_of_b b; rw [← (F.hseq_eq b).1] at hgx
  have hcx_lt : (cid.x : ℤ) < 2 ^ 32 := by have := hg.1; rw [mul_comm] at hgx; omega
  refine ⟨fun _ raw hr => ?_, fun h hh => ?_⟩
  · rw [hraw] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rw [hw]; dsimp only [Width.bits]
    exact ⟨cid.x, evalIntRV_env_ctaidX (envAgrees_threadEnv L cid t), by omega, hcx_lt⟩
  · rw [hholds] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh; rfl

theorem gb_cuts_hold_site500 {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cl : CutLineSummary} {raw500 tMod16 : SymTerm}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV 16 params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hsite : cl.site = 500) (hw : cl.width = .w32) (hlp : summary.loopAt 500 = none)
    (hruns : cl.runs = gb_t14) (hraw : cl.rawVals = [raw500]) (hholds : cl.rawHolds = [gb_mvi_pred500 raw500])
    (htMod16 : tMod16 = gb_t17)
    (hMvi : ∀ (cid : Dim3) (t : ℕ) (b : Fin (B_f sz)),
      Slse16Ctx rv (threadEnv L cid t) M₀ L cid t gb_t14 gb_t47 gb_t19 gb_t6 gb_t13 gb_t34 gb_lse_bterm tMod16 gb_swiz16_addr0
        ((cid.x : ℤ) * 16) ((H_f sz : ℤ) * (seq_f sz b : ℤ)) (ns_f sz b : ℤ) (seq_f sz b : ℤ) (bMemOf L M₀ b) 256 →
      ∃ res, evalIntRV rv (threadEnv L cid t) M₀ raw500 = some res ∧
        0 ≤ res ∧ res < 2 ^ 32 ∧ -1 ≤ toSigned .w32 res ∧ toSigned .w32 res < 256 ∧ toSigned .w32 res < (ns_f sz b : ℤ)) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg hruns_h iter hit; rw [hsite, hlp] at hit ⊢; subst hit; rw [hruns] at hruns_h
  obtain ⟨_, hEven, hViewsMem, _, _, _⟩ := hSafe
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, hcx_lt, _, ht14_1, ht19, ht47⟩ := gb_eval_t14_elim hc F hte hg hcuts hruns_h
  have hml := F.hmax_idx_lt b; have hns_lt := F.hns_lt b; have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have hev : ((H_f sz : ℤ) * (seq_f sz b : ℤ)) % 16 = 0 := by have := hEven b; rw [mul_comm] at this; exact_mod_cast this
  have hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by omega
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by
    by_contra h; have : (seq_f sz b : ℤ) = 0 := by omega
    rw [this, mul_zero] at hrow_lt; omega
  have F' : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) := by
    rw [hBM, hBK, hMS]; exact F
  have ctx : Slse16Ctx rv (threadEnv L cid t) M₀ L cid t gb_t14 gb_t47 gb_t19 gb_t6 gb_t13 gb_t34 gb_lse_bterm tMod16 gb_swiz16_addr0
      ((cid.x : ℤ) * 16) ((H_f sz : ℤ) * (seq_f sz b : ℤ)) (ns_f sz b : ℤ) (seq_f sz b : ℤ) (bMemOf L M₀ b) 256 := {
    he := hte, hp72 := F.hload_72, hp96 := F.hload_96, hp104 := F.hload_104,
    hact := ht14_1, hrb47 := ht47, hrb19 := ht19, hmx := gb_eval_t6 F hte b,
    hns := gb_eval_t13 hc F hte hg hcuts b hb, hseq := gb_eval_t34 F hte b,
    hbmem := (gb_eval_t26_bterm hc F hte hg hcuts b hb).2,
    hmod16 := htMod16 ▸ (gb_eval_t16_t17_t20 hte ht_lt).2.1,
    haddr0 := gb_eval_swiz16_addr0 hte ht_lt,
    ht_lt := ht_lt, hrow0 := by omega, hrow_lt := hrow_lt, hmx_lt := hml,
    hns0 := Nat.cast_nonneg _, hns_lt := by omega, hseq_pos := hseq_pos,
    hmaxS0 := by norm_num, hmaxS_le := by norm_num,
    hLSE := fun s hs => by
      let s_f : Fin (ns_f sz b) := ⟨s, by omega⟩
      set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
      obtain ⟨_, hdiv_lt, _, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
      let h_f : Fin (H_f sz) := ⟨(row / (seq_f sz b : ℤ)).toNat, by omega⟩
      let i_f : Fin (seq_f sz b) := ⟨(row % (seq_f sz b : ℤ)).toNat, by omega⟩
      have hhf : (h_f : ℤ) = row / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
      have hif : (i_f : ℤ) = row % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
      simpa [hhf, hif] using eval_lseaccum_load_bounds_nv cfg F' hViewsMem b s_f h_f i_f
  }
  obtain ⟨res, hres, hr0, hr32, hrm1, hr256, hrns⟩ := hMvi cid t b ctx
  refine ⟨fun _ raw hr => ?_, fun h hh => ?_⟩
  · rw [hraw] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rw [hw]; exact ⟨res, hres, hr0, hr32⟩
  · rw [hholds] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    dsimp only [gb_mvi_pred500]
    have ht404 : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 raw500) = some (toSigned .w32 res) := evalIntRV_signed32_selp hres
    have hc1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .le) (.const (-1)) (gb_signed32 raw500)) = some 1 := by
      simpa [Cmp.eval, hrm1] using evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht404
    have hc2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) (gb_signed32 raw500) (.const 256)) = some 1 := by
      simpa [Cmp.eval, hr256] using evalIntRV_zcmp (c := .lt) ht404 (evalIntRV_const _ _ _ 256)
    have hc3 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) (gb_signed32 raw500) gb_ns_s) = some 1 := by
      simpa [Cmp.eval, hrns] using evalIntRV_zcmp (c := .lt) ht404 (gb_eval_ns_s (rv := rv) F hte b hb).2
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) (evalIntRV_pbin_or_right hc3))).mpr rfl

theorem gb_cuts_hold_site638 {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cl cl500 : CutLineSummary} {raw500 : SymTerm}
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV 16 params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hcl500_mem : cl500 ∈ summary.cutLines) (hcl500_lt : cl500.site < 638) (hlp500 : summary.loopAt cl500.site = none)
    (h500_call : cl500.call = gb_cut500) (h500_runs : cl500.runs = gb_t14)
    (h500_raw : cl500.rawVals = [raw500]) (h500_holds : cl500.rawHolds = [gb_mvi_pred500 raw500])
    (hsite : cl.site = 638) (hw : cl.width = .w32) (hlp : summary.loopAt 638 = none)
    (hruns : cl.runs = .app2 (.pbin .and) gb_t14 (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .gt ⟨.s, .w32⟩) (.var .tid) (.const 255)) gb_t18)))
    (hraw : cl.rawVals = [gb_wmax16]) (hholds : cl.rawHolds = [gb_mvi_pred500 gb_wmax16]) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro hprev cid t hg hruns_h iter hit; rw [hsite, hlp] at hit ⊢; subst hit; rw [hruns] at hruns_h
  obtain ⟨⟨hMS, _⟩, hEven, _, _, _, _⟩ := hSafe
  have ⟨h14, _⟩ := holdsInRV_pbin_and_elim hruns_h
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, hcx_lt, hns2, _, _, _⟩ := gb_eval_t14_elim hc F hte hg hcuts h14
  have hml := F.hmax_idx_lt b; have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have hev : ((H_f sz : ℤ) * (seq_f sz b : ℤ)) % 16 = 0 := by have := hEven b; rw [mul_comm] at this; exact_mod_cast this
  have h500_prev := hprev cl500 hcl500_mem (by rw [hsite]; exact hcl500_lt)
  unfold StructuralSummary.CutLineBodyHoldsRV StructuralSummary.CutValMatchesCutRV at h500_prev
  simp only [hlp500, LoopSummary.InIterationRV, LoopSummary.envAt, h500_call, h500_runs, h500_raw, h500_holds] at h500_prev
  set cta := (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 + ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64)
  have hlane : ∀ t' : ℕ, t' < 256 → t' / 16 = t / 16 →
      -1 ≤ toSigned .w32 (rv.cuts 500 cta t') ∧ toSigned .w32 (rv.cuts 500 cta t') < 256 ∧
      toSigned .w32 (rv.cuts 500 cta t') < (ns_f sz b : ℤ) := by
    intro t' ht' hreq
    have hg' : InGrid L summary.ntid cid t' := ⟨hg.1, hg.2.1, hg.2.2.1, hc.hntid.symm ▸ ht'⟩
    have hte' := envAgrees_threadEnv L cid t'
    have h14' : HoldsInRV rv (threadEnv L cid t') M₀ gb_t14 := by
      rw [holdsInRV_iff_evalIntRV (gb_eval_t14_intro hc F hte' hg' hcuts b hb hcx_lt (hMS b).2 hns2)]
    have h500_b := h500_prev.1 cid t' hg' h14' 0 rfl
    have ⟨raw, hrm, hraw_eq⟩ := h500_prev.2 cid t' hg' h14' 0 rfl cta t' (gb_eval_t1 hte') (evalIntRV_env_tid hte')
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm; rw [hrm] at hraw_eq
    have hp := h500_b.2 (gb_mvi_pred500 raw500) (by simp); dsimp only [gb_mvi_pred500] at hp
    have ⟨hc12, hc3_or⟩ := holdsInRV_pbin_and_elim hp
    have ⟨hc1, hc2⟩ := holdsInRV_pbin_and_elim hc12
    have ht404 : evalIntRV rv (threadEnv L cid t') M₀ (gb_signed32 raw500) = some (toSigned .w32 (rv.cuts 500 cta t')) :=
      evalIntRV_signed32_selp hraw_eq
    have hrm1 : -1 ≤ toSigned .w32 (rv.cuts 500 cta t') := by
      have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht404
      rw [holdsInRV_iff_evalIntRV h] at hc1; simp only [Cmp.eval, decide_eq_true_eq] at hc1; split_ifs at hc1 <;> omega
    have hr256 : toSigned .w32 (rv.cuts 500 cta t') < 256 := by
      have h := evalIntRV_zcmp (c := .lt) ht404 (evalIntRV_const _ _ _ 256)
      rw [holdsInRV_iff_evalIntRV h] at hc2; simp only [Cmp.eval, decide_eq_true_eq] at hc2; split_ifs at hc2 <;> omega
    have hrow_lt' : (cid.x : ℤ) * 16 + ((t' / 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by omega
    have ht405 : evalIntRV rv (threadEnv L cid t') M₀ (gb_signed32 (.var (.sreg .ctaidX))) = some (cid.x : ℤ) := by
      have hs := evalIntRV_signed32_selp (evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) hte'); rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
    have ht406 : evalIntRV rv (threadEnv L cid t') M₀ (gb_signed32 gb_t6) = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) := by
      have hs := evalIntRV_signed32_selp (gb_eval_t6 (rv := rv) F hte' b); rw [toSigned_w32_of_lt hml] at hs; exact hs
    have ht407 : evalIntRV rv (threadEnv L cid t') M₀ gb_row_in_500 = some 1 := by
      dsimp only [gb_row_in_500]
      have hdiv := evalIntRV_zbin_ediv (evalIntRV_env_tid (rv := rv) (M₀ := M₀) hte') (evalIntRV_const _ _ _ 16)
      have hq : (t' : ℤ) / 16 = ((t' / 16 : ℕ) : ℤ) := by omega
      rw [hq] at hdiv
      have h := evalIntRV_zcmp (c := .lt) (evalIntRV_zbin_add (evalIntRV_zbin_mul ht405 (evalIntRV_const _ _ _ 16)) hdiv) ht406
      rw [h, Option.some.injEq]; simp only [Cmp.eval, decide_eq_true_eq, hrow_lt', ↓reduceIte]
    have ht408 : evalIntRV rv (threadEnv L cid t') M₀ (.app1 .pnot gb_row_in_500) = some 0 := by rw [evalIntRV_pnot ht407]; rfl
    rw [holdsInRV_pbin_or_iff ht408 (evalIntRV_zcmp (c := .lt) ht404 (gb_eval_ns_s (rv := rv) F hte' b hb).2)] at hc3_or
    have hrns : toSigned .w32 (rv.cuts 500 cta t') < (ns_f sz b : ℤ) := by
      rcases hc3_or with h0 | h1
      · omega
      · simp only [Cmp.eval, decide_eq_true_eq] at h1; split_ifs at h1 <;> omega
    exact ⟨hrm1, hr256, hrns⟩
  have hxor_lt : ∀ a m : ℕ, a < 256 → m < 16 → (a ^^^ m) < 256 ∧ (a ^^^ m) / 16 = a / 16 := by
    intro a m ha hm
    have : ∀ x : Fin 256, ∀ y : Fin 16, (x.val ^^^ y.val) < 256 ∧ (x.val ^^^ y.val) / 16 = x.val / 16 := by decide
    exact this ⟨a, ha⟩ ⟨m, hm⟩
  have ht1_e := gb_eval_t1 (rv := rv) (M₀ := M₀) hte
  have htid_e := evalIntRV_env_tid (rv := rv) (M₀ := M₀) hte
  have hcxor : ∀ (a : SymTerm) (v m : ℕ), v < 256 → m < 16 →
      evalIntRV rv (threadEnv L cid t) M₀ a = some (v : ℤ) →
      evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const m)) = some ((v ^^^ m : ℕ) : ℤ) := fun a v m hv hm ha => by
    simpa [Int.toNat_natCast] using evalIntRV_xor32 (bas := .b) ha (evalIntRV_const _ _ _ m) (Int.natCast_nonneg _) (by omega) (Int.natCast_nonneg _) (by omega)
  have hpair : ∀ (a : SymTerm) (v : ℕ), v < 256 → v / 16 = t / 16 →
      evalIntRV rv (threadEnv L cid t) M₀ a = some (v : ℤ) →
      ∃ r, evalIntRV rv (threadEnv L cid t) M₀
        (.app2 (.ibin .max ⟨.s, .w32⟩) (.app2 (.cutValue 500 .w32) gb_t1 a)
          (.app2 (.cutValue 500 .w32) gb_t1 (.app2 (.ibin .xor ⟨.b, .w32⟩) a (.const 8)))) = some r ∧
        -1 ≤ toSigned .w32 r ∧ toSigned .w32 r < 256 ∧ toSigned .w32 r < (ns_f sz b : ℤ) := by
    intro a v hv hreq ha
    have h8 := hxor_lt v 8 hv (by decide)
    have ⟨r, hr, _, _, hm1, hm2, hm3⟩ := gb_max_s32_preserve (evalIntRV_cutValue (w := .w32) ht1_e ha)
      (evalIntRV_cutValue (w := .w32) ht1_e (hcxor a v 8 hv (by decide) ha)) (hlane v hv hreq) (hlane (v ^^^ 8) h8.1 (by rw [h8.2, hreq]))
    exact ⟨r, hr, hm1, hm2, hm3⟩
  have hx4 := hcxor _ t 4 ht_lt (by decide) htid_e
  have hx2 := hcxor _ t 2 ht_lt (by decide) htid_e
  have hx24 := hcxor _ (t ^^^ 2) 4 (hxor_lt t 2 ht_lt (by decide)).1 (by decide) hx2
  have hx1 := hcxor _ t 1 ht_lt (by decide) htid_e
  have hx14 := hcxor _ (t ^^^ 1) 4 (hxor_lt t 1 ht_lt (by decide)).1 (by decide) hx1
  have hx12 := hcxor _ (t ^^^ 1) 2 (hxor_lt t 1 ht_lt (by decide)).1 (by decide) hx1
  have hx124 := hcxor _ ((t ^^^ 1) ^^^ 2) 4 (hxor_lt _ 2 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).1 (by decide) hx12
  have ⟨r13, hr13, hb13⟩ := hpair (.var .tid) t ht_lt rfl htid_e
  have ⟨r15, hr15, hb15⟩ := hpair _ (t ^^^ 4) (hxor_lt t 4 ht_lt (by decide)).1 (hxor_lt t 4 ht_lt (by decide)).2 hx4
  have ⟨r17, hr17, hb17⟩ := hpair _ (t ^^^ 2) (hxor_lt t 2 ht_lt (by decide)).1 (hxor_lt t 2 ht_lt (by decide)).2 hx2
  have ⟨r19, hr19, hb19⟩ := hpair _ ((t ^^^ 2) ^^^ 4)
    (hxor_lt _ 4 (hxor_lt t 2 ht_lt (by decide)).1 (by decide)).1
    (by rw [(hxor_lt _ 4 (hxor_lt t 2 ht_lt (by decide)).1 (by decide)).2, (hxor_lt t 2 ht_lt (by decide)).2]) hx24
  have ⟨r22, hr22, hb22⟩ := hpair _ (t ^^^ 1) (hxor_lt t 1 ht_lt (by decide)).1 (hxor_lt t 1 ht_lt (by decide)).2 hx1
  have ⟨r24, hr24, hb24⟩ := hpair _ ((t ^^^ 1) ^^^ 4)
    (hxor_lt _ 4 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).1
    (by rw [(hxor_lt _ 4 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).2, (hxor_lt t 1 ht_lt (by decide)).2]) hx14
  have ⟨r26, hr26, hb26⟩ := hpair _ ((t ^^^ 1) ^^^ 2)
    (hxor_lt _ 2 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).1
    (by rw [(hxor_lt _ 2 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).2, (hxor_lt t 1 ht_lt (by decide)).2]) hx12
  have ⟨r28, hr28, hb28⟩ := hpair _ (((t ^^^ 1) ^^^ 2) ^^^ 4)
    (hxor_lt _ 4 (hxor_lt _ 2 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).1 (by decide)).1
    (by rw [(hxor_lt _ 4 (hxor_lt _ 2 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).1 (by decide)).2,
            (hxor_lt _ 2 (hxor_lt t 1 ht_lt (by decide)).1 (by decide)).2, (hxor_lt t 1 ht_lt (by decide)).2]) hx124
  have ⟨ra, hra, _, _, hba1, hba2, hba3⟩ := gb_max_s32_preserve hr13 hr15 hb13 hb15
  have ⟨rb, hrb, _, _, hbb1, hbb2, hbb3⟩ := gb_max_s32_preserve hr17 hr19 hb17 hb19
  have ⟨r20, hr20, _, _, hb20a, hb20b, hb20c⟩ := gb_max_s32_preserve hra hrb ⟨hba1, hba2, hba3⟩ ⟨hbb1, hbb2, hbb3⟩
  have ⟨rc, hrc, _, _, hbc1, hbc2, hbc3⟩ := gb_max_s32_preserve hr22 hr24 hb22 hb24
  have ⟨rd, hrd, _, _, hbd1, hbd2, hbd3⟩ := gb_max_s32_preserve hr26 hr28 hb26 hb28
  have ⟨r29, hr29, _, _, hb29a, hb29b, hb29c⟩ := gb_max_s32_preserve hrc hrd ⟨hbc1, hbc2, hbc3⟩ ⟨hbd1, hbd2, hbd3⟩
  have ⟨res, hres, hr0, hr32, hrm1, hr256, hrns⟩ := gb_max_s32_preserve hr20 hr29 ⟨hb20a, hb20b, hb20c⟩ ⟨hb29a, hb29b, hb29c⟩
  have hwm : evalIntRV rv (threadEnv L cid t) M₀ gb_wmax16 = some res := hres
  refine ⟨fun _ raw hr => ?_, fun h hh => ?_⟩
  · rw [hraw] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rw [hw]; exact ⟨res, hwm, hr0, hr32⟩
  · rw [hholds] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    dsimp only [gb_mvi_pred500]
    have ht431 : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 gb_wmax16) = some (toSigned .w32 res) := evalIntRV_signed32_selp hwm
    have hc1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .le) (.const (-1)) (gb_signed32 gb_wmax16)) = some 1 := by
      simpa [Cmp.eval, hrm1] using evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht431
    have hc2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) (gb_signed32 gb_wmax16) (.const 256)) = some 1 := by
      simpa [Cmp.eval, hr256] using evalIntRV_zcmp (c := .lt) ht431 (evalIntRV_const _ _ _ 256)
    have hc3 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) (gb_signed32 gb_wmax16) gb_ns_s) = some 1 := by
      simpa [Cmp.eval, hrns] using evalIntRV_zcmp (c := .lt) ht431 (gb_eval_ns_s (rv := rv) F hte b hb).2
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and hc1 hc2) (evalIntRV_pbin_or_right hc3))).mpr rfl

theorem gb_cuts_hold_site675 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) {cl : CutLineSummary}
    (hsite : cl.site = 675) (hw : cl.width = .w32) (hlp : summary.loopAt 675 = none) (hruns : cl.runs = gb_t22)
    (hraw : cl.rawVals = [gb_t58]) (hholds : cl.rawHolds = [.app2 (.zcmp .eq) (gb_signed32 gb_t58) gb_t19436]) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg hruns_h iter hit; rw [hsite, hlp] at hit ⊢; subst hit; rw [hruns] at hruns_h
  have ⟨h15, hrem⟩ := holdsInRV_pbin_and_elim hruns_h
  have ⟨h14, _⟩ := holdsInRV_pbin_and_elim h15
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, _, hcx_lt, _, _, ht19, _⟩ := gb_eval_t14_elim hc F hte hg hcuts h14
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨_, _, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte ht_lt
  have hml := F.hmax_idx_lt b; have hrow_b : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < 2 ^ 31 := by omega
  have ht21 : evalIntRV rv (threadEnv L cid t) M₀ gb_t21 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have hge_e := evalIntRV_setp_s32 (c := .ge) ht21 (gb_eval_t6 F hte b)
  simp only [toSigned_w32_of_lt hrow_b, toSigned_w32_of_lt hml, Cmp.eval, decide_eq_true_eq] at hge_e
  have hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    by_contra hge
    have h1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t21 gb_t6) = some 1 := by rw [hge_e, if_pos (by omega)]
    rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_right h1)] at hrem; omega
  set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
  have hseq_pos : 0 < (seqlen_q b : ℤ) := by
    by_contra h; have h0 : (seqlen_q b : ℤ) = 0 := by omega
    rw [h0, mul_zero] at hrow_lt; omega
  have ht48 : evalIntRV rv (threadEnv L cid t) M₀ gb_t48 = some row := by
    have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt hrow_b] at hs; exact hs
  have ht34 := gb_eval_t34 (rv := rv) F hte b
  have ht58 : evalIntRV rv (threadEnv L cid t) M₀ gb_t58 = some (row % (seqlen_q b : ℤ)) := evalIntRV_zbin_emod ht48 ht34
  have hrem_nn : 0 ≤ row % (seqlen_q b : ℤ) := Int.emod_nonneg _ (ne_of_gt hseq_pos)
  have hrem_lt : row % (seqlen_q b : ℤ) < 2 ^ 31 := lt_trans (Int.emod_lt_of_pos _ hseq_pos) (F.hseq_lt b)
  have ht435 : evalIntRV rv (threadEnv L cid t) M₀ gb_t19435 = some row := by
    have hd := evalIntRV_zbin_tdiv (rv := rv) (M := M₀) (evalIntRV_env_tid hte) (evalIntRV_const _ _ _ 16) (by norm_num)
    have hq : (t : ℤ).tdiv 16 = ((t / 16 : ℕ) : ℤ) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [hq] at hd; exact evalIntRV_zbin_add (evalIntRV_zbin_mul (evalIntRV_env_ctaidX hte) (evalIntRV_const _ _ _ 16)) hd
  have ht436 : evalIntRV rv (threadEnv L cid t) M₀ gb_t19436 = some (row % (seqlen_q b : ℤ)) := by
    have h := evalIntRV_zbin_tmod ht435 ht34 (ne_of_gt hseq_pos); rw [Int.tmod_eq_emod_of_nonneg (by omega)] at h; exact h
  refine ⟨fun _ raw hr => ?_, fun h hh => ?_⟩
  · rw [hraw] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rw [hw]; dsimp only [Width.bits]
    exact ⟨_, ht58, hrem_nn, by omega⟩
  · rw [hholds] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    have hs : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 gb_t58) = some (row % (seqlen_q b : ℤ)) := by
      have s := evalIntRV_signed32_selp ht58; rw [toSigned_w32_of_lt hrem_lt] at s; exact s
    have hcmp : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .eq) (gb_signed32 gb_t58) gb_t19436) = some 1 := by
      rw [evalIntRV_zcmp (c := .eq) hs ht436]; simp only [Cmp.eval, decide_true, ↓reduceIte]
    exact (holdsInRV_iff_evalIntRV hcmp).mpr rfl

theorem gb_cuts_hold_site676 {summary : StructuralSummary} (hc : GbCutFacts summary)
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) {cl : CutLineSummary}
    (hsite : cl.site = 676) (hw : cl.width = .w32) (hlp : summary.loopAt 676 = none) (hruns : cl.runs = gb_t22)
    (hraw : cl.rawVals = [gb_t49]) (hholds : cl.rawHolds = [.app2 (.zcmp .eq) (gb_signed32 gb_t49) gb_t19437]) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro _ cid t hg hruns_h iter hit; rw [hsite, hlp] at hit ⊢; subst hit; rw [hruns] at hruns_h
  have ⟨h15, hrem⟩ := holdsInRV_pbin_and_elim hruns_h
  have ⟨h14, _⟩ := holdsInRV_pbin_and_elim h15
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, _, hcx_lt, _, _, ht19, _⟩ := gb_eval_t14_elim hc F hte hg hcuts h14
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨_, _, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte ht_lt
  have hml := F.hmax_idx_lt b; have hrow_b : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < 2 ^ 31 := by omega
  have ht21 : evalIntRV rv (threadEnv L cid t) M₀ gb_t21 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have hge_e := evalIntRV_setp_s32 (c := .ge) ht21 (gb_eval_t6 F hte b)
  simp only [toSigned_w32_of_lt hrow_b, toSigned_w32_of_lt hml, Cmp.eval, decide_eq_true_eq] at hge_e
  have hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    by_contra hge
    have h1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t21 gb_t6) = some 1 := by rw [hge_e, if_pos (by omega)]
    rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_right h1)] at hrem; omega
  set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
  have hseq_pos : 0 < (seqlen_q b : ℤ) := by
    by_contra h; have h0 : (seqlen_q b : ℤ) = 0 := by omega
    rw [h0, mul_zero] at hrow_lt; omega
  have ht48 : evalIntRV rv (threadEnv L cid t) M₀ gb_t48 = some row := by
    have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt hrow_b] at hs; exact hs
  have ht34 := gb_eval_t34 (rv := rv) F hte b
  have ht49 : evalIntRV rv (threadEnv L cid t) M₀ gb_t49 = some (row / (seqlen_q b : ℤ)) := evalIntRV_zbin_ediv ht48 ht34
  have hdiv_nn : 0 ≤ row / (seqlen_q b : ℤ) := Int.ediv_nonneg (by omega) (le_of_lt hseq_pos)
  have hdiv_lt : row / (seqlen_q b : ℤ) < 2 ^ 31 := lt_trans (Int.ediv_lt_of_lt_mul hseq_pos (by linarith)) F.hH_lt
  have ht435 : evalIntRV rv (threadEnv L cid t) M₀ gb_t19435 = some row := by
    have hd := evalIntRV_zbin_tdiv (rv := rv) (M := M₀) (evalIntRV_env_tid hte) (evalIntRV_const _ _ _ 16) (by norm_num)
    have hq : (t : ℤ).tdiv 16 = ((t / 16 : ℕ) : ℤ) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    rw [hq] at hd; exact evalIntRV_zbin_add (evalIntRV_zbin_mul (evalIntRV_env_ctaidX hte) (evalIntRV_const _ _ _ 16)) hd
  have ht437 : evalIntRV rv (threadEnv L cid t) M₀ gb_t19437 = some (row / (seqlen_q b : ℤ)) := by
    have h := evalIntRV_zbin_tdiv ht435 ht34 (ne_of_gt hseq_pos); rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at h; exact h
  refine ⟨fun _ raw hr => ?_, fun h hh => ?_⟩
  · rw [hraw] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rw [hw]; dsimp only [Width.bits]
    exact ⟨_, ht49, hdiv_nn, by omega⟩
  · rw [hholds] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    have hs : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 gb_t49) = some (row / (seqlen_q b : ℤ)) := by
      have s := evalIntRV_signed32_selp ht49; rw [toSigned_w32_of_lt hdiv_lt] at s; exact s
    have hcmp : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .eq) (gb_signed32 gb_t49) gb_t19437) = some 1 := by
      rw [evalIntRV_zcmp (c := .eq) hs ht437]; simp only [Cmp.eval, decide_true, ↓reduceIte]
    exact (holdsInRV_iff_evalIntRV hcmp).mpr rfl

theorem gb_cuts_hold_site687 {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {cl cl638 : CutLineSummary}
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV 16 params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hcl638_mem : cl638 ∈ summary.cutLines) (hcl638_lt : cl638.site < 687) (h638_w : cl638.width = .w32)
    (hlp638 : summary.loopAt cl638.site = none)
    (h638_call : cl638.call = .app2 (.cutValue 638 .w32) gb_t1 (.var .tid))
    (h638_runs : cl638.runs = .app2 (.pbin .and) gb_t14 (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .gt ⟨.s, .w32⟩) (.var .tid) (.const 255)) gb_t18)))
    (h638_raw : cl638.rawVals = [gb_wmax16]) (h638_holds : cl638.rawHolds = [gb_mvi_pred500 gb_wmax16])
    (hsite : cl.site = 687) (hw : cl.width = .w32) (hlp : summary.loopAt 687 = none)
    (hruns : cl.runs = gb_t14) (hraw : cl.rawVals = [gb_bcast_val]) (hholds : cl.rawHolds = [gb_mvi_pred687 gb_bcast_val]) :
    summary.CutLineHoldsAtRV L M₀ rv cl := by
  intro hprev cid t hg hruns_h iter hit; rw [hsite, hlp] at hit ⊢; subst hit; rw [hruns] at hruns_h
  obtain ⟨⟨hMS, _⟩, hEven, _, _, hSpecH, hSpecSeq⟩ := hSafe
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, hcx_lt, hns2, ht14_1, ht19, _⟩ := gb_eval_t14_elim hc F hte hg hcuts hruns_h
  have hml := F.hmax_idx_lt b; have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have hev : ((H_f sz : ℤ) * (seq_f sz b : ℤ)) % 16 = 0 := by have := hEven b; rw [mul_comm] at this; exact_mod_cast this
  have hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by omega
  have ⟨ht438, ht444⟩ := gb_eval_bcast_tL (rv := rv) (M₀ := M₀) hte ht_lt
  set tL : ℕ := (t / 16) * 16
  have htL_lt : tL < 256 := by omega
  have ht445 : evalIntRV rv (threadEnv L cid t) M₀ gb_bcast_tL_adj = some (tL : ℤ) := by
    dsimp only [gb_bcast_tL_adj]
    have hs1 := evalIntRV_shr_s32_of_lt (k := 31) ht444 (evalIntRV_const _ _ _ 31) (by decide) (by omega) (by omega)
    have hq1 : (tL : ℤ) / 2 ^ 31 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega); rw [hq1] at hs1
    have hs2 := evalIntRV_shr_u32 (k := 28) hs1 (evalIntRV_const _ _ _ 28) (by decide) (by omega) (by omega)
    have hq2 : (0 : ℤ) / 2 ^ 28 = 0 := rfl; rw [hq2] at hs2
    simpa using evalIntRV_add32_exact (bas := .s) ht444 hs2 (by omega) (by omega)
  have ht446 : evalIntRV rv (threadEnv L cid t) M₀ gb_bcast_tL_ne0 = some 0 := by
    dsimp only [gb_bcast_tL_ne0]
    have hand := evalIntRV_and32 (bas := .b) ht445 (evalIntRV_const _ _ _ 4294967280) (by omega) (by omega) (by norm_num) (by norm_num)
    have hand_eq : ((tL : ℤ).toNat &&& (4294967280 : ℤ).toNat) = tL := by
      rw [Int.toNat_natCast, show (4294967280 : ℤ).toNat = 4294967280 from rfl]
      have : ∀ r : Fin 16, ((r.val * 16) &&& 4294967280) = r.val * 16 := by decide
      exact this ⟨t / 16, by omega⟩
    rw [hand_eq] at hand
    have hsub := evalIntRV_sub32_exact (bas := .s) ht444 hand (by omega) (by omega); rw [sub_self] at hsub
    simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using evalIntRV_setp_s32 (c := .ne) hsub (evalIntRV_const _ _ _ 0)
  have ht447 : evalIntRV rv (threadEnv L cid t) M₀ gb_bcast_g1 = some 1 := by
    dsimp only [gb_bcast_g1]
    have hgt := evalIntRV_setp_s32 (c := .gt) ht444 (evalIntRV_const _ _ _ 255)
    simp only [toSigned_w32_of_lt (by omega : (tL : ℤ) < 2 ^ 31), toSigned_w32_of_lt (by norm_num : (255 : ℤ) < 2 ^ 31),
      Cmp.eval, decide_eq_true_eq, show ¬((tL : ℤ) > 255) by omega, ↓reduceIte] at hgt
    have hlt := evalIntRV_setp_u64 (c := .lt) ht444 (evalIntRV_const _ _ _ 256)
    simp only [Cmp.eval, decide_eq_true_eq, show (tL : ℤ) < 256 by omega, ↓reduceIte] at hlt
    rw [evalIntRV_pbin_and (evalIntRV_pbin_and ht14_1 (by rw [evalIntRV_pnot (evalIntRV_pbin_or hgt ht446)])) hlt]; rfl
  have ht448 : evalIntRV rv (threadEnv L cid t) M₀ gb_bcast_a2 = some (((t / 16 : ℕ) : ℤ) * 4 + 16384) := by
    dsimp only [gb_bcast_a2]
    have hshr := evalIntRV_shr_s32_of_lt (k := 4) ht445 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have hq : (tL : ℤ) / 2 ^ 4 = ((t / 16 : ℕ) : ℤ) := by dsimp only [tL]; omega
    rw [hq] at hshr
    have ha := evalIntRV_add32_exact (bas := .s) (evalIntRV_shl32_exact (bas := .b) (k := 2) hshr (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega))
      (evalIntRV_const _ _ _ 16384) (by omega) (by omega)
    rw [ha, Option.some.injEq]; ring
  have ht449 : evalIntRV rv (threadEnv L cid t) M₀ gb_bcast_g2 = some 1 := by
    dsimp only [gb_bcast_g2]
    have heq := evalIntRV_setp_s64 (c := .eq) ht448 ht438
    simp only [toSigned_w64_of_lt (by omega : ((t / 16 : ℕ) : ℤ) * 4 + 16384 < 2 ^ 63), Cmp.eval, decide_eq_true_eq, ↓reduceIte] at heq
    rw [evalIntRV_pbin_and ht447 heq]; rfl
  have ht450 : evalIntRV rv (threadEnv L cid t) M₀ gb_bcast_cond = some 1 :=
    evalIntRV_pbin_or_left (by rw [evalIntRV_pbin_and ht14_1 ht449]; rfl)
  set cta := (((cid.z : ℤ) * 140737488355328 % 2 ^ 64 + ((cid.y : ℤ) * 2147483648 % 2 ^ 64 + (cid.x : ℤ)) % 2 ^ 64) % 2 ^ 64)
  have ht451 : evalIntRV rv (threadEnv L cid t) M₀ gb_bcast_val = some (rv.cuts 638 cta tL) := by
    dsimp only [gb_bcast_val]; rw [evalIntRV, evalRunVal_selp_true ht450]
    exact evalIntRV_cutValue (w := .w32) (gb_eval_t1 hte) ht444
  have h638_prev := hprev cl638 hcl638_mem (by rw [hsite]; exact hcl638_lt)
  unfold StructuralSummary.CutLineBodyHoldsRV StructuralSummary.CutValMatchesCutRV at h638_prev
  simp only [hlp638, LoopSummary.InIterationRV, LoopSummary.envAt, h638_call, h638_runs, h638_raw, h638_holds] at h638_prev
  have hgL : InGrid L summary.ntid cid tL := ⟨hg.1, hg.2.1, hg.2.2.1, hc.hntid.symm ▸ htL_lt⟩
  have hteL := envAgrees_threadEnv L cid tL
  have h638_runs_h : HoldsInRV rv (threadEnv L cid tL) M₀
      (.app2 (.pbin .and) gb_t14 (.app1 .pnot (.app2 (.pbin .or) (.app2 (.setp .gt ⟨.s, .w32⟩) (.var .tid) (.const 255)) gb_t18))) := by
    have ht14L := gb_eval_t14_intro hc F hteL hgL hcuts b hb hcx_lt (hMS b).2 hns2
    have hgtL := evalIntRV_setp_s32 (rv := rv) (M := M₀) (c := .gt) (evalIntRV_env_tid hteL) (evalIntRV_const _ _ _ 255)
    simp only [toSigned_w32_of_lt (by omega : (tL : ℤ) < 2 ^ 31), toSigned_w32_of_lt (by norm_num : (255 : ℤ) < 2 ^ 31),
      Cmp.eval, decide_eq_true_eq, show ¬((tL : ℤ) > 255) by omega, ↓reduceIte] at hgtL
    have ht17L := (gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hteL htL_lt).2.1
    have hmod0 : tL % 16 = 0 := by dsimp only [tL]; omega
    rw [hmod0] at ht17L
    have ht18L : evalIntRV rv (threadEnv L cid tL) M₀ gb_t18 = some 0 := by
      dsimp only [gb_t18]
      simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using evalIntRV_setp_s32 (c := .ne) ht17L (evalIntRV_const _ _ _ 0)
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and ht14L (by rw [evalIntRV_pnot (evalIntRV_pbin_or hgtL ht18L)]))).mpr rfl
  have h638_b := h638_prev.1 cid tL hgL h638_runs_h 0 rfl
  obtain ⟨raw, hrm, hraw_eq⟩ := h638_prev.2 cid tL hgL h638_runs_h 0 rfl cta tL (gb_eval_t1 hteL) (evalIntRV_env_tid hteL)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrm; subst hrm
  obtain ⟨z, hz_eq, hz0, hz32⟩ := h638_b.1 rfl gb_wmax16 (by simp)
  rw [hraw_eq, Option.some.injEq] at hz_eq; subst hz_eq
  have hp := h638_b.2 (gb_mvi_pred500 gb_wmax16) (by simp); dsimp only [gb_mvi_pred500] at hp
  have ⟨hc12, hc3_or⟩ := holdsInRV_pbin_and_elim hp
  have ⟨hc1, hc2⟩ := holdsInRV_pbin_and_elim hc12
  set res := rv.cuts 638 cta tL
  have ht431 : evalIntRV rv (threadEnv L cid tL) M₀ (gb_signed32 gb_wmax16) = some (toSigned .w32 res) := evalIntRV_signed32_selp hraw_eq
  have hrm1 : -1 ≤ toSigned .w32 res := by
    have h := evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht431
    rw [holdsInRV_iff_evalIntRV h] at hc1; simp only [Cmp.eval, decide_eq_true_eq] at hc1; split_ifs at hc1 <;> omega
  have hr256 : toSigned .w32 res < 256 := by
    have h := evalIntRV_zcmp (c := .lt) ht431 (evalIntRV_const _ _ _ 256)
    rw [holdsInRV_iff_evalIntRV h] at hc2; simp only [Cmp.eval, decide_eq_true_eq] at hc2; split_ifs at hc2 <;> omega
  have ht405L : evalIntRV rv (threadEnv L cid tL) M₀ (gb_signed32 (.var (.sreg .ctaidX))) = some (cid.x : ℤ) := by
    have hs := evalIntRV_signed32_selp (evalIntRV_env_ctaidX (rv := rv) (M₀ := M₀) hteL); rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
  have ht406L : evalIntRV rv (threadEnv L cid tL) M₀ (gb_signed32 gb_t6) = some ((H_f sz : ℤ) * (seq_f sz b : ℤ)) := by
    have hs := evalIntRV_signed32_selp (gb_eval_t6 (rv := rv) F hteL b); rw [toSigned_w32_of_lt hml] at hs; exact hs
  have ht407L : evalIntRV rv (threadEnv L cid tL) M₀ gb_row_in_500 = some 1 := by
    dsimp only [gb_row_in_500]
    have hdiv := evalIntRV_zbin_ediv (evalIntRV_env_tid (rv := rv) (M₀ := M₀) hteL) (evalIntRV_const _ _ _ 16)
    have hq : (tL : ℤ) / 16 = ((t / 16 : ℕ) : ℤ) := by dsimp only [tL]; omega
    rw [hq] at hdiv
    have h := evalIntRV_zcmp (c := .lt) (evalIntRV_zbin_add (evalIntRV_zbin_mul ht405L (evalIntRV_const _ _ _ 16)) hdiv) ht406L
    rw [h, Option.some.injEq]; simp only [Cmp.eval, decide_eq_true_eq, hrow_lt, ↓reduceIte]
  have ht408L : evalIntRV rv (threadEnv L cid tL) M₀ (.app1 .pnot gb_row_in_500) = some 0 := by rw [evalIntRV_pnot ht407L]; rfl
  rw [holdsInRV_pbin_or_iff ht408L (evalIntRV_zcmp (c := .lt) ht431 (gb_eval_ns_s (rv := rv) F hteL b hb).2)] at hc3_or
  have hrns : toSigned .w32 res < (ns_f sz b : ℤ) := by
    rcases hc3_or with h0 | h1
    · omega
    · simp only [Cmp.eval, decide_eq_true_eq] at h1; split_ifs at h1 <;> omega
  refine ⟨fun _ raw hr => ?_, fun h hh => ?_⟩
  · rw [hraw] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rw [hw]; rw [h638_w] at hz32; exact ⟨res, ht451, hz0, hz32⟩
  · rw [hholds] at hh; simp only [List.mem_cons, List.not_mem_nil, or_false] at hh; subst hh
    dsimp only [gb_mvi_pred687]
    have ht452 : evalIntRV rv (threadEnv L cid t) M₀ (gb_signed32 gb_bcast_val) = some (toSigned .w32 res) := evalIntRV_signed32_selp ht451
    have ht411 := (gb_eval_ns_s (rv := rv) F hte b hb).2
    have ht454 : evalIntRV rv (threadEnv L cid t) M₀
        (.app2 (.pbin .and) (.app2 (.pbin .and) (.app2 (.zcmp .le) (.const (-1)) (gb_signed32 gb_bcast_val))
          (.app2 (.zcmp .lt) (gb_signed32 gb_bcast_val) (.const 256)))
          (.app2 (.pbin .or) gb_nlt_row (.app2 (.zcmp .lt) (gb_signed32 gb_bcast_val) gb_ns_s))) = some 1 := by
      have c1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .le) (.const (-1)) (gb_signed32 gb_bcast_val)) = some 1 := by
        simpa [Cmp.eval, hrm1] using evalIntRV_zcmp (c := .le) (evalIntRV_const _ _ _ (-1)) ht452
      have c2 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) (gb_signed32 gb_bcast_val) (.const 256)) = some 1 := by
        simpa [Cmp.eval, hr256] using evalIntRV_zcmp (c := .lt) ht452 (evalIntRV_const _ _ _ 256)
      have c3 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .lt) (gb_signed32 gb_bcast_val) gb_ns_s) = some 1 := by
        simpa [Cmp.eval, hrns] using evalIntRV_zcmp (c := .lt) ht452 ht411
      rw [evalIntRV_pbin_and (evalIntRV_pbin_and c1 c2) (evalIntRV_pbin_or_right c3)]; rfl
    have ht455 := evalIntRV_zbin_add ht452 (evalIntRV_const _ _ _ 1)
    have ht456 := evalIntRV_zbin_emod ht455 (evalIntRV_const _ _ _ 4)
    have hc_rem : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.zcmp .le) (.app2 (.zbin .emod .int) (.app2 (.zbin .add .int) (gb_signed32 gb_bcast_val) (.const 1)) (.const 4)) gb_ns_s) = some 1 := by
      simpa [Cmp.eval, show (toSigned .w32 res + 1) % 4 ≤ (ns_f sz b : ℤ) by omega] using evalIntRV_zcmp (c := .le) ht456 ht411
    have ht457 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.pbin .or) gb_nlt_row
        (.app2 (.zcmp .le) (.app2 (.zbin .add .int) (.app2 (.zbin .mul .int) (.const 4) (.app2 (.zbin .ediv .int)
          (.app2 (.zbin .add .int) (gb_signed32 gb_bcast_val) (.const 1)) (.const 4)))
          (.app2 (.zbin .emod .int) (.app2 (.zbin .add .int) (gb_signed32 gb_bcast_val) (.const 1)) (.const 4))) gb_ns_s)) = some 1 := by
      have hadd := evalIntRV_zbin_add (evalIntRV_zbin_mul (evalIntRV_const _ _ _ 4) (evalIntRV_zbin_ediv ht455 (evalIntRV_const _ _ _ 4))) ht456
      have hc := evalIntRV_zcmp (c := .le) hadd ht411
      simp only [Cmp.eval, decide_eq_true_eq, show 4 * ((toSigned .w32 res + 1) / 4) + (toSigned .w32 res + 1) % 4 ≤ (ns_f sz b : ℤ) by omega, ↓reduceIte] at hc
      exact evalIntRV_pbin_or_right hc
    have ht460 : evalIntRV rv (threadEnv L cid t) M₀ gb_spec_row_ok = some 1 := by
      dsimp only [gb_spec_row_ok]
      have ht20 := (gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte ht_lt).2.2
      have ht21 : evalIntRV rv (threadEnv L cid t) M₀ gb_t21 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) :=
        evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
      have ht48 : evalIntRV rv (threadEnv L cid t) M₀ gb_t48 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) := by
        have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
      have hcz_pure : (gb_signed32 (.var (.sreg .ctaidZ))).eval (fun var => match withRunVal rv (threadEnv L cid t) var with | some (.int z) => some z | _ => none) = some (b : ℤ) := by
        have hB := F.hB_lt; have hcz_lt31 : ¬((2147483648 : ℤ) ≤ (cid.z : ℤ)) := by omega
        simp [gb_signed32, SymTerm.eval, Fn2.eval, withRunVal, threadEnv, Cmp.eval, hcz_lt31, hb]
      have hmul := evalIntRV_zbin_mul (evalIntRV_specElem_1 (rv := rv) (env := threadEnv L cid t) (M := M₀) (name := "sz.seqlen_q") (ty := .nat) hcz_pure (hSpecSeq b))
        (evalIntRV_specElem_0 (rv := rv) (env := threadEnv L cid t) (M := M₀) (name := "sz.H") (ty := .nat) hSpecH)
      have hlt_spec : evalIntRV rv (threadEnv L cid t) M₀
          (.app2 (.zcmp .lt) gb_t48 (.app2 (.zbin .mul .int) (.app1 (.specElem "sz.seqlen_q" .nat) (.app2 .idxCons (gb_signed32 (.var (.sreg .ctaidZ))) (.const 0)))
            (.app1 (.specElem "sz.H" .nat) (.const 0)))) = some 1 := by
        have hlt' : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (seq_f sz b : ℤ) * (H_f sz : ℤ) := by linarith
        have h := evalIntRV_zcmp (c := .lt) ht48 hmul
        rw [h, Option.some.injEq]; simp only [Cmp.eval, decide_eq_true_eq, hlt', ↓reduceIte]
      exact evalIntRV_pbin_or_right (evalIntRV_pbin_or_right hlt_spec)
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and (evalIntRV_pbin_and (evalIntRV_pbin_and ht454 (evalIntRV_pbin_or_right hc_rem)) ht457) ht460)).mpr rfl

theorem gb_noPadding_lse {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {w : WriteEventSummary} {cid : Dim3} {t iter : ℕ} {idx : List ℤ}
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz))
      (FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) Unit}
    {o : TensorLayout (Outcome (FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz))
      (FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) Unit)}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)).Layout = some layout)
    (ho : layout.outputs[w.elem.view]? = some o)
    (hloop : w.loop = none) (hspan : w.span = 1) (hguard : w.guard = gb_t22)
    (helem : w.elem = { view := 1, indices := [gb_t30, gb_t36, gb_t37] })
    (hg : InGrid L summary.ntid cid t)
    (hit : LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter)
    (hgd : HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard)
    (hidx : w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx) :
    ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  rw [hloop] at hit hgd hidx; subst hit; dsimp only [LoopSummary.envAt] at hgd hidx
  rw [hguard] at hgd; have ⟨h15, hrem⟩ := holdsInRV_pbin_and_elim hgd; have ⟨h14, _⟩ := holdsInRV_pbin_and_elim h15
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, hcx_lt, _, _, ht19, _⟩ := gb_eval_t14_elim hc F hte hg hcuts h14
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨_, _, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte ht_lt
  have hml := F.hmax_idx_lt b; have hcx_b : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < 2 ^ 31 := by omega
  have ht21 : evalIntRV rv (threadEnv L cid t) M₀ gb_t21 = some ((cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)) :=
    evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega)
  have hge_e := evalIntRV_setp_s32 (c := .ge) ht21 (gb_eval_t6 F hte b)
  simp only [toSigned_w32_of_lt hcx_b, toSigned_w32_of_lt hml, Cmp.eval, decide_eq_true_eq] at hge_e
  have hrow_lt : (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    by_contra hge
    have h1 : evalIntRV rv (threadEnv L cid t) M₀ (.app2 (.setp .ge ⟨.s, .w32⟩) gb_t21 gb_t6) = some 1 := by rw [hge_e, if_pos (by omega)]
    rw [holdsInRV_pnot_iff (evalIntRV_pbin_or_right h1)] at hrem; omega
  have ⟨ht30, ht36, ht37, _⟩ := gb_eval_t30_t36_t37 (rv := rv) F hte ht_lt b hb hrow_lt
  set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by
    by_contra h; have h0 : (seq_f sz b : ℤ) = 0 := by omega
    rw [h0, mul_zero] at hrow_lt; omega
  obtain ⟨_, hdiv_lt, _, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
  let h_f : Fin (H_f sz) := ⟨(row / (seq_f sz b : ℤ)).toNat, by omega⟩
  let i_f : Fin (seq_f sz b) := ⟨(row % (seq_f sz b : ℤ)).toNat, by omega⟩
  have F' : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) := by
    rw [hBM, hBK, hMS]; exact F
  obtain ⟨view, hv1, _, _, hinSh, _⟩ := eval_lse_view_nv cfg F' hlay
  rw [helem] at ho hidx; have ho' : o = view := Option.some.inj (ho.symm.trans hv1); subst ho'
  simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht36, ht37,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Option.some.injEq] at hidx
  refine ⟨0, by rw [hspan]; decide, ?_⟩
  rw [← hidx]; simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, Int.ofNat_zero, add_zero]
  exact hinSh b h_f i_f _ (by simp only [List.cons.injEq, true_and, and_true]; exact ⟨by dsimp only [h_f]; omega, by dsimp only [i_f]; omega⟩)

theorem gb_noPadding_o {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {w : WriteEventSummary} {cid : Dim3} {t iter : ℕ} {idx : List ℤ}
    {layout : Spec.Layout (FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz))
      (FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) Unit}
    {o : TensorLayout (Outcome (FlashAttnFwdCombine_State 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz))
      (FlashAttnFwdCombine_In 𝕜 (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)) Unit)}
    (cfg : NonVarlenCfg params binding) (hBM : cfg.kBlockM = 16) (hBK : cfg.kBlockK = 64) (hMS : cfg.kMaxSplits = 256)
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (dOff : ℕ) (hdOff : dOff < 4) {oW : Width} (hoW : cfg.oFmt.regWidth? = some oW)
    (hlay : (@FlashAttnFwdCombine_spec 𝕜 _ _ _ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz)).Layout = some layout)
    (ho : layout.outputs[w.elem.view]? = some o)
    (hloop : w.loop = none) (hspan_pos : 0 < w.span) (hguard : w.guard = gb_t55)
    (helem : w.elem = { view := 0, indices := [gb_t30, gb_t37, gb_t64, gb_dIdx dOff] })
    (hg : InGrid L summary.ntid cid t)
    (hit : LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter)
    (hgd : HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard)
    (hidx : w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx) :
    ∃ k < w.span, o.shape.InShape (bumpLast idx k) := by
  rw [hloop] at hit hgd hidx; subst hit; dsimp only [LoopSummary.envAt] at hgd hidx
  rw [hguard] at hgd; have ⟨h14, h54⟩ := holdsInRV_pbin_and_elim hgd
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, _, hrow_lt, hd3_lt, _, _, _, _, _⟩ := gb_eval_t55_elim hc F hte hg hcuts h14 h54
  set row : ℤ := (cid.x : ℤ) * 16 + ((t / 16 : ℕ) : ℤ)
  set d0 : ℤ := (cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨ht30, _, ht37, ht64⟩ := gb_eval_t30_t36_t37 (rv := rv) F hte ht_lt b hb hrow_lt
  have ⟨ht66, ht67, ht68⟩ := gb_eval_t68 hc (rv := rv) F hte hg
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by
    by_contra h; have h0 : (seq_f sz b : ℤ) = 0 := by omega
    rw [h0, mul_zero] at hrow_lt; omega
  obtain ⟨hdiv_nn, hdiv_lt, hrem_nn, hrem_lt⟩ := div_lt_of_mul_lt hseq_pos (by omega) hrow_lt
  let i_f : Fin (seq_f sz b) := ⟨(row % (seq_f sz b : ℤ)).toNat, by omega⟩
  let h_f : Fin (H_f sz) := ⟨(row / (seq_f sz b : ℤ)).toNat, by omega⟩
  let d_f : Fin (Dv_f sz) := ⟨(d0 + (dOff : ℤ)).toNat, by omega⟩
  have hDv_lt := F.hDv_lt
  have hd_ev : evalIntRV rv (threadEnv L cid t) M₀ (gb_dIdx dOff) = some (d_f : ℤ) := by
    dsimp only [gb_dIdx]; split_ifs with hk0
    · subst hk0; rw [ht68, Option.some.injEq]; dsimp only [d_f, d0]; omega
    · have h1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ (dOff : ℤ)) ht66 (by omega) (by omega)
      have h2 := evalIntRV_add64_exact (bas := .s) h1 ht67 (by omega) (by omega)
      rw [h2, Option.some.injEq]; dsimp only [d_f, d0]; omega
  have F' : PreFactsNV cfg.kBlockM cfg.kBlockK cfg.kMaxSplits L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) := by
    rw [hBM, hBK, hMS]; exact F
  obtain ⟨view, hv0, _, _, hinSh, _⟩ := eval_o_view_nv cfg (oW := oW) hoW F' hlay
  rw [helem] at ho hidx; have ho' : o = view := Option.some.inj (ho.symm.trans hv0); subst ho'
  simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht37, ht64, hd_ev,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Option.some.injEq] at hidx
  refine ⟨0, hspan_pos, ?_⟩
  rw [← hidx]; simp only [bumpLast, List.reverse_cons, List.reverse_nil, List.nil_append, Int.ofNat_zero, add_zero]
  have hif : (i_f : ℤ) = row % (seq_f sz b : ℤ) := by dsimp only [i_f]; omega
  have hhf : (h_f : ℤ) = row / (seq_f sz b : ℤ) := by dsimp only [h_f]; omega
  exact hinSh b i_f h_f d_f _ (by simp only [List.cons.injEq, true_and, and_true]; exact ⟨hif, hhf⟩)

theorem gb_oneWriter_o_aligned {summary : StructuralSummary}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜}
    {w : WriteEventSummary} {cid : Dim3} {t iter : ℕ} {idx : List ℤ}
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (dOff : ℕ) (hdOff2 : dOff % 2 = 0) (hdOff : dOff < 4)
    (hloop : w.loop = none) (hspan : w.span = 2) (hguard : w.guard = gb_t55)
    (helem : w.elem = { view := 0, indices := [gb_t30, gb_t37, gb_t64, gb_dIdx dOff] })
    (hg : InGrid L summary.ntid cid t)
    (hit : LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter)
    (hgd : HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard)
    (hidx : w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ = some idx) :
    idx ≠ [] ∧ (2 : ℤ) ∣ idx.getLastD 0 := by
  rw [hloop] at hit hgd hidx; subst hit; dsimp only [LoopSummary.envAt] at hgd hidx
  rw [hguard] at hgd; have ⟨h14, h54⟩ := holdsInRV_pbin_and_elim hgd
  have hte := envAgrees_threadEnv L cid t
  obtain ⟨b, hb, _, hrow_lt, hd3_lt, _, _, _, _, _⟩ := gb_eval_t55_elim hc F hte hg hcuts h14 h54
  have ht_lt : t < 256 := hc.hntid ▸ hg.2.2.2
  have ⟨ht30, _, ht37, ht64⟩ := gb_eval_t30_t36_t37 (rv := rv) F hte ht_lt b hb hrow_lt
  have ⟨ht66, ht67, ht68⟩ := gb_eval_t68 hc (rv := rv) F hte hg
  have hDv_lt := F.hDv_lt
  have hd_ev : evalIntRV rv (threadEnv L cid t) M₀ (gb_dIdx dOff) = some ((cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4 + (dOff : ℤ)) := by
    dsimp only [gb_dIdx]; split_ifs with hk0
    · subst hk0; rw [ht68, Option.some.injEq]; omega
    · have h1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ (dOff : ℤ)) ht66 (by omega) (by omega)
      have h2 := evalIntRV_add64_exact (bas := .s) h1 ht67 (by omega) (by omega)
      rw [h2, Option.some.injEq]; omega
  rw [helem] at hidx
  simp only [ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht37, ht64, hd_ev,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Option.some.injEq] at hidx
  subst hidx; refine ⟨List.cons_ne_nil _ _, ?_⟩
  change (2 : ℤ) ∣ ((cid.y : ℤ) * 64 + ((t % 16 : ℕ) : ℤ) * 4 + (dOff : ℤ))
  exact ⟨(cid.y : ℤ) * 32 + ((t % 16 : ℕ) : ℤ) * 2 + (dOff / 2 : ℕ), by omega⟩

private theorem gb_writerAtRV_zxy {rv : RunVal 𝕜} {L : Launch 𝕜} {M₀ : Mem 𝕜} {w : WriteEventSummary}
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

theorem gb_writerAtRV_o_f16_d2 {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ} {rv : RunVal 𝕜}
    {wk : WriteEventSummary}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv) (hd2 : (d_f : ℕ) % 4 = 2 ∨ (d_f : ℕ) % 4 = 3)
    (hloop : wk.loop = none)
    (hcx : wk.writerCta.lookup (.sreg .ctaidX) = some (ga_o_f16_cx 16))
    (hcy : wk.writerCta.lookup (.sreg .ctaidY) = some gb_o_f16_cy2)
    (hcz : wk.writerCta.lookup (.sreg .ctaidZ) = some ga_o_f16_cz)
    (hthr : wk.writerThread = gb_o_f16_thr2) :
    wk.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      some (⟨((h_f : ℕ) * seqlen_q b + (i_f : ℕ)) / 16, (d_f : ℕ) / 64, b.val⟩,
            (((h_f : ℕ) * seqlen_q b + (i_f : ℕ)) % 16) * 16 + ((d_f : ℕ) % 64) / 4, 0) := by
  let idx : List ℤ := [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
  let env := atIndices (launchEnv L) idx
  have ⟨hz, _, hx, _⟩ := eval_nv_o_writer_f16 (rv := rv) F b i_f h_f d_f (Or.inl ⟨rfl, rfl⟩)
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt; have hml := F.hmax_idx_lt b
  set row : ℕ := (h_f : ℕ) * seqlen_q b + (i_f : ℕ)
  have hrow_lt : (row : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    have hseq_pos : 0 < (seqlen_q b : ℤ) := by have := i_f.isLt; omega
    have := mul_lt_of_div_lt hseq_pos (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt) (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
    dsimp only [row]; push_cast; omega
  have ho1 : evalIntRV rv env M₀ (.var (.outIndex 1)) = some (i_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho2 : evalIntRV rv env M₀ (.var (.outIndex 2)) = some (h_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho3 : evalIntRV rv env M₀ (.var (.outIndex 3)) = some (d_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have hp176 : evalIntRV rv env M₀ (.var (.param 176 .w32)) = some (seqlen_q b : ℤ) := by
    have h := F.hload_176; rw [F.h176_of_b b, ← (F.hseq_eq b).1] at h
    simp [env, evalIntRV, evalRunVal, withRunVal, atIndices, launchEnv, threadEnv, h]
  have hcol_val : ((d_f : ℕ) / 4 * 4 : ℕ) * 2 = (d_f : ℕ) * 2 - (d_f : ℕ) % 2 * 2 - 4 := by omega
  have hcol2 : evalIntRV rv env M₀ gb_o_f16_col2 = some ((((d_f : ℕ) / 4 * 8 : ℕ) : ℤ)) := by
    dsimp only [gb_o_f16_col2]
    have hrem := evalIntRV_zbin_emod ho3 (evalIntRV_const _ _ _ 2)
    have hm1 := evalIntRV_mulLo64 (bas := .s) hrem (evalIntRV_const _ _ _ (-2))
    have ha1 := evalIntRV_add64 (bas := .s) (evalIntRV_const _ _ _ (-4)) hm1
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) ho3 (evalIntRV_const _ _ _ 2) (by omega) (by have := d_f.isLt; omega)
    have ha2 := evalIntRV_add64 (bas := .s) ha1 hm2
    rw [ha2, Option.some.injEq]
    simp only [Int.emod_add_emod, Int.add_emod_emod]
    have heq : (-4 : ℤ) + (d_f : ℤ) % 2 * (-2) + (d_f : ℤ) * 2 = (((d_f : ℕ) / 4 * 8 : ℕ) : ℤ) := by omega
    rw [heq]; exact Int.emod_eq_of_lt (by omega) (by have := d_f.isLt; omega)
  have hy_ev : evalIntRV rv env M₀ gb_o_f16_cy2 = some (((d_f : ℕ) / 64 : ℕ) : ℤ) := by
    dsimp only [gb_o_f16_cy2]
    have h := evalIntRV_div_u64 hcol2 (evalIntRV_const _ _ _ 128) (by omega) (by have := d_f.isLt; omega) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have hrow_ev : evalIntRV rv env M₀ ga_o_f16_row = some ((row : ℤ) * 2) := by
    dsimp only [ga_o_f16_row]
    have hhs_le : (h_f : ℤ) * (seqlen_q b : ℤ) ≤ (row : ℤ) := by dsimp only [row]; push_cast; omega
    have hhs := evalIntRV_mulLo64_exact (bas := .s) ho2 hp176 (by positivity) (by omega)
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) hhs (evalIntRV_const _ _ _ 2) (by positivity) (by omega)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) ho1 (evalIntRV_const _ _ _ 2) (by omega) (by omega)
    have ha := evalIntRV_add64_exact (bas := .s) hm1 hm2 (by positivity) (by dsimp only [row] at hrow_lt; push_cast at hrow_lt; omega)
    rw [ha, Option.some.injEq]; dsimp only [row]; push_cast; ring
  have ht_ev : evalIntRV rv env M₀ gb_o_f16_thr2 = some (((row % 16) * 16 + ((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by
    dsimp only [gb_o_f16_thr2]
    have hrc := evalIntRV_rem_u64 hcol2 (evalIntRV_const _ _ _ 128) (by omega) (by norm_num) (by norm_num)
    have hrc_eq : (((d_f : ℕ) / 4 * 8 : ℕ) : ℤ) % 128 = ((((d_f : ℕ) % 64) / 4 * 8 : ℕ) : ℤ) := by omega
    rw [hrc_eq] at hrc
    have hshrC := evalIntRV_shr_u64 (k := 3) hrc (evalIntRV_const _ _ _ 3) (by decide) (by omega) (by omega)
    have hshrC_eq : ((((d_f : ℕ) % 64) / 4 * 8 : ℕ) : ℤ) / 2 ^ 3 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hshrC_eq] at hshrC
    have handC := evalIntRV_and64 (bas := .u) hshrC (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have handC_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat = ((d_f : ℕ) % 64) / 4 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨(d_f : ℕ) % 64 / 4, by omega⟩
    rw [handC_eq] at handC
    have hshlC := evalIntRV_shl64 (bas := .u) (k := 0) handC (evalIntRV_const _ _ _ 0) (by decide)
    have hshlC_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 2 ^ 0 % 2 ^ 64 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hshlC_eq] at hshlC
    have hrr := evalIntRV_rem_u64 hrow_ev (evalIntRV_const _ _ _ 32) (by omega) (by norm_num) (by norm_num)
    have hrr_eq : (row : ℤ) * 2 % 32 = (((row % 16) * 2 : ℕ) : ℤ) := by omega
    rw [hrr_eq] at hrr
    have hshrR := evalIntRV_shr_u64 (k := 1) hrr (evalIntRV_const _ _ _ 1) (by decide) (by omega) (by omega)
    have hshrR_eq : (((row % 16) * 2 : ℕ) : ℤ) / 2 ^ 1 = ((row % 16 : ℕ) : ℤ) := by omega
    rw [hshrR_eq] at hshrR
    have handR := evalIntRV_and64 (bas := .u) hshrR (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have handR_eq : ((row % 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat = row % 16 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩
    rw [handR_eq] at handR
    have hshlR := evalIntRV_shl64 (bas := .u) (k := 4) handR (evalIntRV_const _ _ _ 4) (by decide)
    have hshlR_eq : ((row % 16 : ℕ) : ℤ) * 2 ^ 4 % 2 ^ 64 = (((row % 16) * 16 : ℕ) : ℤ) := by omega
    rw [hshlR_eq] at hshlR
    have hor1 := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hshlC (by norm_num) (by norm_num) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at hor1
    have hor2 := evalIntRV_or64 (bas := .u) hor1 hshlR (by omega) (by omega) (by omega) (by omega)
    have hor2_eq : (((d_f : ℕ) % 64 / 4 : ℕ) : ℤ).toNat ||| (((row % 16) * 16 : ℕ) : ℤ).toNat = (row % 16) * 16 + ((d_f : ℕ) % 64) / 4 := by
      rw [Int.toNat_natCast, Int.toNat_natCast]
      have : ∀ a c : Fin 16, (c.val ||| (a.val * 16)) = a.val * 16 + c.val := by decide
      exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩ ⟨(d_f : ℕ) % 64 / 4, by omega⟩
    rw [hor2_eq] at hor2
    have hor3 := evalIntRV_or64 (bas := .u) hor2 (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [hor3, Option.some.injEq, Int.toNat_natCast, show Int.toNat 0 = 0 from rfl, Nat.or_zero]
  exact gb_writerAtRV_zxy hloop hcx hcy hcz hx hy_ev hz (by rw [hthr]; exact ht_ev)

theorem gb_writerAtRV_o_fp32_k {L : Launch 𝕜} {M₀ : Mem 𝕜} {B H Dv : ℕ} {seqlen_q numSplits : Fin B → ℕ} {rv : RunVal 𝕜}
    {wk : WriteEventSummary}
    (F : PreFactsNV 16 64 256 L M₀ B H Dv seqlen_q numSplits)
    (b : Fin B) (i_f : Fin (seqlen_q b)) (h_f : Fin H) (d_f : Fin Dv) (r : ℕ) (hr : (d_f : ℕ) % 4 = r)
    (hloop : wk.loop = none)
    (hcx : wk.writerCta.lookup (.sreg .ctaidX) = some (ga_o_fp32_cx 16))
    (hcy : wk.writerCta.lookup (.sreg .ctaidY) = some (gb_o_fp32_cy_k r))
    (hcz : wk.writerCta.lookup (.sreg .ctaidZ) = some ga_o_fp32_cz)
    (hthr : wk.writerThread = gb_o_fp32_thr_k r) :
    wk.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      some (⟨((h_f : ℕ) * seqlen_q b + (i_f : ℕ)) / 16, (d_f : ℕ) / 64, b.val⟩,
            (((h_f : ℕ) * seqlen_q b + (i_f : ℕ)) % 16) * 16 + ((d_f : ℕ) % 64) / 4, 0) := by
  let idx : List ℤ := [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
  let env := atIndices (launchEnv L) idx
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt; have hml := F.hmax_idx_lt b
  set row : ℕ := (h_f : ℕ) * seqlen_q b + (i_f : ℕ)
  have hrow_lt : (row : ℤ) < (H : ℤ) * (seqlen_q b : ℤ) := by
    have hseq_pos : 0 < (seqlen_q b : ℤ) := by have := i_f.isLt; omega
    have := mul_lt_of_div_lt hseq_pos (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt) (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
    dsimp only [row]; push_cast; omega
  have ho0 : evalIntRV rv env M₀ (.var (.outIndex 0)) = some (b : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho1 : evalIntRV rv env M₀ (.var (.outIndex 1)) = some (i_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho2 : evalIntRV rv env M₀ (.var (.outIndex 2)) = some (h_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho3 : evalIntRV rv env M₀ (.var (.outIndex 3)) = some (d_f : ℤ) := by simp [env, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have hp176 : evalIntRV rv env M₀ (.var (.param 176 .w32)) = some (seqlen_q b : ℤ) := by
    have h := F.hload_176; rw [F.h176_of_b b, ← (F.hseq_eq b).1] at h
    simp [env, evalIntRV, evalRunVal, withRunVal, atIndices, launchEnv, threadEnv, h]
  have hz_ev : evalIntRV rv env M₀ ga_o_fp32_cz = some (b : ℤ) := by
    dsimp only [ga_o_fp32_cz]
    have h := evalIntRV_div_u64 (evalIntRV_mulLo64_exact (bas := .s) ho0 (evalIntRV_const _ _ _ 4) (by omega) (by omega))
      (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have hcol0 := evalIntRV_mulLo64_exact (bas := .s) ho3 (evalIntRV_const _ _ _ 4) (by omega) (by have := d_f.isLt; omega)
  have hcol_k : evalIntRV rv env M₀ (gb_o_fp32_col_k r) = some ((d_f : ℤ) * 4 - (r : ℤ) * 4) := by
    dsimp only [gb_o_fp32_col_k, ga_o_fp32_col]; split_ifs with hr0
    · subst hr0; rw [hcol0, Option.some.injEq]; omega
    · have ha := evalIntRV_add64 (bas := .s) (evalIntRV_const _ _ _ (-(r * 4 : ℤ))) hcol0
      rw [ha, Option.some.injEq]
      have heq : (-(r * 4 : ℤ) + (d_f : ℤ) * 4) = (d_f : ℤ) * 4 - (r : ℤ) * 4 := by ring
      rw [heq]; exact Int.emod_eq_of_lt (by omega) (by have := d_f.isLt; omega)
  have hrow_ev : evalIntRV rv env M₀ ga_o_fp32_row = some ((row : ℤ) * 4) := by
    dsimp only [ga_o_fp32_row]
    have hhs_le : (h_f : ℤ) * (seqlen_q b : ℤ) ≤ (row : ℤ) := by dsimp only [row]; push_cast; omega
    have hhs := evalIntRV_mulLo64_exact (bas := .s) ho2 hp176 (by positivity) (by omega)
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) hhs (evalIntRV_const _ _ _ 4) (by positivity) (by omega)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) ho1 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have ha := evalIntRV_add64_exact (bas := .s) hm1 hm2 (by positivity) (by dsimp only [row] at hrow_lt; push_cast at hrow_lt; omega)
    rw [ha, Option.some.injEq]; dsimp only [row]; push_cast; ring
  have hy_ev : evalIntRV rv env M₀ (gb_o_fp32_cy_k r) = some (((d_f : ℕ) / 64 : ℕ) : ℤ) := by
    dsimp only [gb_o_fp32_cy_k]
    have h := evalIntRV_div_u64 hcol_k (evalIntRV_const _ _ _ 256) (by omega) (by have := d_f.isLt; omega) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have hx_ev : evalIntRV rv env M₀ (ga_o_fp32_cx 16) = some ((row / 16 : ℕ) : ℤ) := by
    dsimp only [ga_o_fp32_cx]
    change evalIntRV rv env M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) ga_o_fp32_row (.const 64)) = some ((row / 16 : ℕ) : ℤ)
    have h := evalIntRV_div_u64 hrow_ev (evalIntRV_const _ _ _ 64) (by omega) (by omega) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have ht_ev : evalIntRV rv env M₀ (gb_o_fp32_thr_k r) = some (((row % 16) * 16 + ((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by
    dsimp only [gb_o_fp32_thr_k]
    have hrc := evalIntRV_rem_u64 hcol_k (evalIntRV_const _ _ _ 256) (by omega) (by norm_num) (by norm_num)
    have hrc_eq : ((d_f : ℤ) * 4 - (r : ℤ) * 4) % 256 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 16 := by omega
    rw [hrc_eq] at hrc
    have hshrC := evalIntRV_shr_u64 (k := 4) hrc (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have hshrC_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 16 / 2 ^ 4 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hshrC_eq] at hshrC
    have handC := evalIntRV_and64 (bas := .u) hshrC (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have handC_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat = ((d_f : ℕ) % 64) / 4 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨(d_f : ℕ) % 64 / 4, by omega⟩
    rw [handC_eq] at handC
    have hshlC := evalIntRV_shl64 (bas := .u) (k := 0) handC (evalIntRV_const _ _ _ 0) (by decide)
    have hshlC_eq : ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) * 2 ^ 0 % 2 ^ 64 = ((((d_f : ℕ) % 64) / 4 : ℕ) : ℤ) := by omega
    rw [hshlC_eq] at hshlC
    have hrr := evalIntRV_rem_u64 hrow_ev (evalIntRV_const _ _ _ 64) (by omega) (by norm_num) (by norm_num)
    have hrr_eq : (row : ℤ) * 4 % 64 = (((row % 16) * 4 : ℕ) : ℤ) := by omega
    rw [hrr_eq] at hrr
    have hshrR := evalIntRV_shr_u64 (k := 2) hrr (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    have hshrR_eq : (((row % 16) * 4 : ℕ) : ℤ) / 2 ^ 2 = ((row % 16 : ℕ) : ℤ) := by omega
    rw [hshrR_eq] at hshrR
    have handR := evalIntRV_and64 (bas := .u) hshrR (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have handR_eq : ((row % 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat = row % 16 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩
    rw [handR_eq] at handR
    have hshlR := evalIntRV_shl64 (bas := .u) (k := 4) handR (evalIntRV_const _ _ _ 4) (by decide)
    have hshlR_eq : ((row % 16 : ℕ) : ℤ) * 2 ^ 4 % 2 ^ 64 = (((row % 16) * 16 : ℕ) : ℤ) := by omega
    rw [hshlR_eq] at hshlR
    have hor1 := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hshlC (by norm_num) (by norm_num) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at hor1
    have hor2 := evalIntRV_or64 (bas := .u) hor1 hshlR (by omega) (by omega) (by omega) (by omega)
    have hor2_eq : (((d_f : ℕ) % 64 / 4 : ℕ) : ℤ).toNat ||| (((row % 16) * 16 : ℕ) : ℤ).toNat = (row % 16) * 16 + ((d_f : ℕ) % 64) / 4 := by
      rw [Int.toNat_natCast, Int.toNat_natCast]
      have : ∀ a c : Fin 16, (c.val ||| (a.val * 16)) = a.val * 16 + c.val := by decide
      exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩ ⟨(d_f : ℕ) % 64 / 4, by omega⟩
    rw [hor2_eq] at hor2
    have hor3 := evalIntRV_or64 (bas := .u) hor2 (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [hor3, Option.some.injEq, Int.toNat_natCast, show Int.toNat 0 = 0 from rfl, Nat.or_zero]
  exact gb_writerAtRV_zxy hloop hcx hcy hcz hx_ev hy_ev hz_ev (by rw [hthr]; exact ht_ev)

theorem gb_elements_written_lse {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {w0 : WriteEventSummary}
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV 16 params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv)
    (hw0_mem : w0 ∈ summary.writes) (hw0_loop : w0.loop = none) (hw0_span : w0.span = 1)
    (hw0_guard : w0.guard = gb_t22) (hw0_elem : w0.elem = { view := 1, indices := [gb_t30, gb_t36, gb_t37] })
    (hw0_cy : w0.writerCta.lookup (.sreg .ctaidY) = some (.const 0))
    (hw0_cz : w0.writerCta.lookup (.sreg .ctaidZ) = some gb_t38)
    (hw0_cx : w0.writerCta.lookup (.sreg .ctaidX) = some (.app2 (.ibin .div ⟨.u, .w64⟩) gb_t40 (.const 64)))
    (hw0_thr : w0.writerThread = gb_t43)
    (b : Fin (B_f sz)) (h_f : Fin (H_f sz)) (i_f : Fin (seq_f sz b)) :
    let idx : List ℤ := [(b : ℤ), (h_f : ℤ), (i_f : ℤ)]
    ∃ w ∈ summary.writes, w.elem.view = 1 ∧ ∃ cid t iter,
      w.writerAtRV L M₀ rv idx = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
      runPos idx w.span < w.span ∧
      (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map (bumpLast · (runPos idx w.span)) = some idx := by
  intro idx
  obtain ⟨⟨hMS, hDv_pos⟩, _, _, _, _, _⟩ := hSafe
  obtain ⟨hns_gt1, hml15⟩ := hMS b
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b
  set row : ℕ := (h_f : ℕ) * seq_f sz b + (i_f : ℕ)
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by have := i_f.isLt; omega
  have hrow_lt : (row : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have := mul_lt_of_div_lt hseq_pos (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt) (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
    dsimp only [row]; push_cast; omega
  set cx : ℕ := row / 16; set tid : ℕ := (row % 16) * 16; let cid : Dim3 := ⟨cx, 0, b.val⟩
  have htid_lt : tid < 256 := by omega
  have hgrid : InGrid L summary.ntid cid tid := by
    have hgx := F.hgx_of_b b; rw [← (F.hseq_eq b).1] at hgx
    refine ⟨?_, ?_, by rw [F.hgz]; exact b.isLt, hc.hntid.symm ▸ htid_lt⟩
    · have : (cid.x : ℤ) < (L.nctaid.x : ℤ) := by rw [hgx, mul_comm]; dsimp only [cid, cx]; omega
      exact_mod_cast this
    · have : (0 : ℤ) < (L.nctaid.y : ℤ) := by rw [F.hgy]; omega
      exact_mod_cast this
  have hte := envAgrees_threadEnv L cid tid
  have hcx_lt : (cid.x : ℤ) < ((H_f sz : ℤ) * (seq_f sz b : ℤ) + 15) / 16 := by dsimp only [cid, cx]; omega
  have h14_e := gb_eval_t14_intro hc F hte hgrid hcuts b rfl hcx_lt hml15 (by omega)
  have hrow_eq : (cid.x : ℤ) * 16 + ((tid / 16 : ℕ) : ℤ) = (row : ℤ) := by dsimp only [cid, cx, tid]; omega
  have h22 : HoldsInRV rv (threadEnv L cid tid) M₀ gb_t22 := by
    have ⟨_, ht17, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte htid_lt
    have hcy0 : evalIntRV rv (threadEnv L cid tid) M₀ (.app2 (.setp .ne ⟨.s, .w32⟩) (.var (.sreg .ctaidY)) (.const 0)) = some 0 := by
      simpa [cid, toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using
        evalIntRV_setp_s32 (rv := rv) (M := M₀) (c := .ne) (evalIntRV_env_ctaidY hte) (evalIntRV_const _ _ _ 0)
    have ht15 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t15 = some 1 := by
      dsimp only [gb_t15]; rw [evalIntRV_pbin_and h14_e (by rw [evalIntRV_pnot hcy0])]; rfl
    have hmod0 : tid % 16 = 0 := by dsimp only [tid]; omega
    rw [hmod0] at ht17
    have ht18 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t18 = some 0 := by
      dsimp only [gb_t18]
      simpa [toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31), Cmp.eval] using evalIntRV_setp_s32 (c := .ne) ht17 (evalIntRV_const _ _ _ 0)
    have ht19 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t19 = some ((cx : ℤ) * 16) :=
      evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX hte) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have ht21 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t21 = some (row : ℤ) := by
      dsimp only [gb_t21]
      have h := evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega); rw [h, hrow_eq]
    have hge := evalIntRV_setp_s32 (c := .ge) ht21 (gb_eval_t6 F hte b)
    simp only [toSigned_w32_of_lt (by omega : (row : ℤ) < 2 ^ 31), toSigned_w32_of_lt (F.hmax_idx_lt b), Cmp.eval,
      decide_eq_true_eq, show ¬((row : ℤ) ≥ (H_f sz : ℤ) * (seq_f sz b : ℤ)) by omega, ↓reduceIte] at hge
    dsimp only [gb_t22]; exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and ht15 (by rw [evalIntRV_pnot (evalIntRV_pbin_or ht18 hge)]))).mpr rfl
  have ⟨ht30, ht36, ht37, _⟩ := gb_eval_t30_t36_t37 (rv := rv) F hte htid_lt b rfl (by omega)
  have hdiv_row : (row : ℤ) / (seq_f sz b : ℤ) = (h_f : ℤ) := by
    dsimp only [row]; push_cast; rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hseq_pos),
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt), zero_add]
  have hrem_row : (row : ℤ) % (seq_f sz b : ℤ) = (i_f : ℤ) := by
    dsimp only [row]; push_cast; rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)]
  rw [hrow_eq, hdiv_row] at ht36; rw [hrow_eq, hrem_row] at ht37
  let envI := atIndices (launchEnv L) idx
  have ho0 : evalIntRV rv envI M₀ (.var (.outIndex 0)) = some (b : ℤ) := by simp [envI, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho1 : evalIntRV rv envI M₀ (.var (.outIndex 1)) = some (h_f : ℤ) := by simp [envI, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have ho2 : evalIntRV rv envI M₀ (.var (.outIndex 2)) = some (i_f : ℤ) := by simp [envI, idx, evalIntRV, evalRunVal, withRunVal, atIndices]
  have hp176 : evalIntRV rv envI M₀ (.var (.param 176 .w32)) = some (seq_f sz b : ℤ) := by
    have h := F.hload_176; rw [F.h176_of_b b, ← (F.hseq_eq b).1] at h
    simp [envI, evalIntRV, evalRunVal, withRunVal, atIndices, launchEnv, threadEnv, h]
  have hwz : evalIntRV rv envI M₀ gb_t38 = some (b : ℤ) := by
    dsimp only [gb_t38]
    have h := evalIntRV_div_u64 (evalIntRV_mulLo64_exact (bas := .s) ho0 (evalIntRV_const _ _ _ 4) (by omega) (by omega))
      (evalIntRV_const _ _ _ 4) (by omega) (by omega) (by norm_num)
    rw [h, Option.some.injEq]; omega
  have ht40_e : evalIntRV rv envI M₀ gb_t40 = some ((row : ℤ) * 4) := by
    dsimp only [gb_t40, gb_t39]
    have hhs_nn : 0 ≤ (seq_f sz b : ℤ) * (h_f : ℤ) := by positivity
    have hhs_le : (seq_f sz b : ℤ) * (h_f : ℤ) ≤ (row : ℤ) := by dsimp only [row]; push_cast; nlinarith
    have hml := F.hmax_idx_lt b
    have hhs := evalIntRV_mulLo64_exact (bas := .s) hp176 ho1 hhs_nn (by omega)
    have hm1 := evalIntRV_mulLo64_exact (bas := .s) hhs (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have hm2 := evalIntRV_mulLo64_exact (bas := .s) ho2 (evalIntRV_const _ _ _ 4) (by omega) (by omega)
    have ha := evalIntRV_add64_exact (bas := .s) hm2 hm1 (by omega) (by omega)
    rw [ha, Option.some.injEq]; dsimp only [row]; push_cast; ring
  have hwx : evalIntRV rv envI M₀ (.app2 (.ibin .div ⟨.u, .w64⟩) gb_t40 (.const 64)) = some (cx : ℤ) := by
    have hml := F.hmax_idx_lt b
    have h := evalIntRV_div_u64 ht40_e (evalIntRV_const _ _ _ 64) (by omega) (by omega) (by norm_num)
    rw [h, Option.some.injEq]; dsimp only [cx]; omega
  have hwt : evalIntRV rv envI M₀ gb_t43 = some (tid : ℤ) := by
    dsimp only [gb_t43, gb_t42, gb_t41]
    have hml := F.hmax_idx_lt b
    have hrr := evalIntRV_rem_u64 ht40_e (evalIntRV_const _ _ _ 64) (by omega) (by norm_num) (by norm_num)
    have hrr_eq : (row : ℤ) * 4 % 64 = (((row % 16) * 4 : ℕ) : ℤ) := by omega
    rw [hrr_eq] at hrr
    have hshr := evalIntRV_shr_u64 (k := 2) hrr (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    have hshr_eq : (((row % 16) * 4 : ℕ) : ℤ) / 2 ^ 2 = ((row % 16 : ℕ) : ℤ) := by omega
    rw [hshr_eq] at hshr
    have hand := evalIntRV_and64 (bas := .u) hshr (evalIntRV_const _ _ _ 15) (by omega) (by omega) (by norm_num) (by norm_num)
    have hand_eq : ((row % 16 : ℕ) : ℤ).toNat &&& (15 : ℤ).toNat = row % 16 := by
      rw [Int.toNat_natCast, show (15 : ℤ).toNat = 15 from rfl]
      have : ∀ n : Fin 16, (n.val &&& 15) = n.val := by decide
      exact this ⟨row % 16, Nat.mod_lt _ (by decide)⟩
    rw [hand_eq] at hand
    have hshl := evalIntRV_shl64 (bas := .u) (k := 4) hand (evalIntRV_const _ _ _ 4) (by decide)
    have hshl_eq : ((row % 16 : ℕ) : ℤ) * 2 ^ 4 % 2 ^ 64 = (tid : ℤ) := by dsimp only [tid]; omega
    rw [hshl_eq] at hshl
    have hor1 := evalIntRV_or64 (bas := .u) (evalIntRV_const _ _ _ 0) hshl (by norm_num) (by norm_num) (by omega) (by omega)
    simp only [Int.toNat_zero, Int.toNat_natCast, Nat.zero_or] at hor1
    have hor2 := evalIntRV_or64 (bas := .u) hor1 (evalIntRV_const _ _ _ 0) (by omega) (by omega) (by norm_num) (by norm_num)
    rw [hor2, Option.some.injEq, Int.toNat_natCast, show Int.toNat 0 = 0 from rfl, Nat.or_zero]
  refine ⟨w0, hw0_mem, by rw [hw0_elem], cid, tid, 0,
    gb_writerAtRV_zxy hw0_loop hw0_cx hw0_cy hw0_cz hwx rfl hwz (by rw [hw0_thr]; exact hwt), hgrid,
    by rw [hw0_loop]; rfl, by rw [hw0_loop, hw0_guard]; exact h22,
    by rw [hw0_span]; change ((i_f : ℤ) % 1).toNat < 1; omega, ?_⟩
  rw [hw0_loop, hw0_elem, hw0_span]
  simp only [LoopSummary.envAt, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht36, ht37,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
    List.getLastD, List.getLast?, Option.getD, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    Nat.cast_one, Int.emod_one, Int.toNat_zero, Int.ofNat_zero, add_zero]; rfl

theorem gb_elements_written_o_k {summary : StructuralSummary} {params : List Param} {binding : Binding}
    {Sizes : Type} {B_f H_f Dv_f : Sizes → ℕ} {seq_f ns_f : (sz : Sizes) → Fin (B_f sz) → ℕ}
    {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes} {rv : RunVal 𝕜} {wk : WriteEventSummary}
    (hc : GbCutFacts summary)
    (F : PreFactsNV 16 64 256 L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz))
    (hSafe : SafeNonVarlenRV 16 params binding L M₀ (B_f sz) (H_f sz) (Dv_f sz) (seq_f sz) (ns_f sz) rv)
    (hcuts : summary.CutValSatisfiesRV L M₀ rv) (dOff span : ℕ) (hspan_pos : 0 < span)
    (b : Fin (B_f sz)) (i_f : Fin (seq_f sz b)) (h_f : Fin (H_f sz)) (d_f : Fin (Dv_f sz))
    (hd_match : (d_f : ℕ) % 4 = dOff + (d_f : ℕ) % span)
    (hwk_mem : wk ∈ summary.writes) (hwk_loop : wk.loop = none) (hwk_span : wk.span = span)
    (hwk_guard : wk.guard = gb_t55) (hwk_elem : wk.elem = { view := 0, indices := [gb_t30, gb_t37, gb_t64, gb_dIdx dOff] })
    (hwk_at : wk.writerAtRV L M₀ rv [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)] =
      some (⟨((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) / 16, (d_f : ℕ) / 64, b.val⟩,
            (((h_f : ℕ) * seq_f sz b + (i_f : ℕ)) % 16) * 16 + ((d_f : ℕ) % 64) / 4, 0)) :
    let idx : List ℤ := [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
    ∃ w ∈ summary.writes, w.elem.view = 0 ∧ ∃ cid t iter,
      w.writerAtRV L M₀ rv idx = some (cid, t, iter) ∧ InGrid L summary.ntid cid t ∧
      LoopSummary.InIterationRV rv w.loop (threadEnv L cid t) M₀ iter ∧
      HoldsInRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀ w.guard ∧
      runPos idx w.span < w.span ∧
      (w.elem.indicesAtRV rv (LoopSummary.envAt w.loop (threadEnv L cid t) iter) M₀).map (bumpLast · (runPos idx w.span)) = some idx := by
  intro idx
  obtain ⟨⟨hMS, _⟩, _, _, _, _, _⟩ := hSafe
  obtain ⟨hns_gt1, hml15⟩ := hMS b
  have hB_lt := F.hB_lt; have hH_lt := F.hH_lt; have hseq_lt := F.hseq_lt b; have hDv_lt := F.hDv_lt
  set row : ℕ := (h_f : ℕ) * seq_f sz b + (i_f : ℕ)
  have hseq_pos : 0 < (seq_f sz b : ℤ) := by have := i_f.isLt; omega
  have hrow_lt : (row : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) := by
    have := mul_lt_of_div_lt hseq_pos (Nat.cast_nonneg _) (Nat.cast_lt.mpr h_f.isLt) (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)
    dsimp only [row]; push_cast; omega
  set cx : ℕ := row / 16; set cy : ℕ := (d_f : ℕ) / 64; set tid : ℕ := (row % 16) * 16 + ((d_f : ℕ) % 64) / 4
  let cid : Dim3 := ⟨cx, cy, b.val⟩
  have htid_lt : tid < 256 := by omega
  have hgrid : InGrid L summary.ntid cid tid := by
    have hgx := F.hgx_of_b b; rw [← (F.hseq_eq b).1] at hgx
    refine ⟨?_, ?_, by rw [F.hgz]; exact b.isLt, hc.hntid.symm ▸ htid_lt⟩
    · have : (cid.x : ℤ) < (L.nctaid.x : ℤ) := by rw [hgx, mul_comm]; dsimp only [cid, cx]; omega
      exact_mod_cast this
    · have : (cid.y : ℤ) < (L.nctaid.y : ℤ) := by rw [F.hgy]; have := d_f.isLt; dsimp only [cid, cy]; omega
      exact_mod_cast this
  have hte := envAgrees_threadEnv L cid tid
  have hcx_lt : (cid.x : ℤ) < ((H_f sz : ℤ) * (seq_f sz b : ℤ) + 15) / 16 := by dsimp only [cid, cx]; omega
  have h14_e := gb_eval_t14_intro hc F hte hgrid hcuts b rfl hcx_lt hml15 (by omega)
  have hrow_eq : (cid.x : ℤ) * 16 + ((tid / 16 : ℕ) : ℤ) = (row : ℤ) := by dsimp only [cid, cx, tid]; omega
  have h55 : HoldsInRV rv (threadEnv L cid tid) M₀ gb_t55 := by
    have ⟨_, ht17, ht20⟩ := gb_eval_t16_t17_t20 (rv := rv) (M₀ := M₀) hte htid_lt
    have ht5 := gb_eval_t5 hc F hte hgrid hcuts
    have ht19 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t19 = some ((cx : ℤ) * 16) :=
      evalIntRV_shl32_exact (bas := .b) (k := 4) (evalIntRV_env_ctaidX hte) (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have ht47 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t47 = some ((cx : ℤ) * 16) :=
      evalIntRV_shl32_exact (bas := .b) (k := 4) ht5 (evalIntRV_const _ _ _ 4) (by decide) (by omega) (by omega)
    have hlt_r := evalIntRV_setp_s32 (c := .lt) (evalIntRV_add32_exact (bas := .s) ht47 ht20 (by omega) (by omega)) (gb_eval_t6 F hte b)
    simp only [toSigned_w32_of_lt (by omega : (cx : ℤ) * 16 + ((tid / 16 : ℕ) : ℤ) < 2 ^ 31),
      toSigned_w32_of_lt (F.hmax_idx_lt b), Cmp.eval, decide_eq_true_eq,
      show (cx : ℤ) * 16 + ((tid / 16 : ℕ) : ℤ) < (H_f sz : ℤ) * (seq_f sz b : ℤ) by omega, ↓reduceIte] at hlt_r
    have ht21 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t21 = some (row : ℤ) := by
      dsimp only [gb_t21]
      have h := evalIntRV_add32_exact (bas := .s) ht19 ht20 (by omega) (by omega); rw [h, hrow_eq]
    have ht48 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t48 = some (row : ℤ) := by
      have hs := evalIntRV_signed32_selp ht21; rw [toSigned_w32_of_lt (by omega)] at hs; exact hs
    have hdiv_row : (row : ℤ) / (seq_f sz b : ℤ) = (h_f : ℤ) := by
      dsimp only [row]; push_cast; rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hseq_pos),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt), zero_add]
    have ht49 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t49 = some (h_f : ℤ) := by
      dsimp only [gb_t49]; rw [evalIntRV_zbin_ediv ht48 (gb_eval_t34 F hte b), hdiv_row]
    have ht50 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t50 = some (h_f : ℤ) := by
      dsimp only [gb_t50]; rw [evalIntRV, evalRunVal_selp_true hlt_r]; exact ht49
    have h50_ge0 : evalIntRV rv (threadEnv L cid tid) M₀ (.app2 (.setp .lt ⟨.s, .w32⟩) gb_t50 (.const 0)) = some 0 := by
      have h := evalIntRV_setp_s32 (c := .lt) ht50 (evalIntRV_const _ _ _ 0)
      simpa [toSigned_w32_of_lt (by omega : (h_f : ℤ) < 2 ^ 31), toSigned_w32_of_lt (by norm_num : (0 : ℤ) < 2 ^ 31),
        Cmp.eval, show ¬((h_f : ℤ) < 0) by omega] using h
    have ht51 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t51 = some (((tid % 16 : ℕ) : ℤ) * 4) := by
      have : tid % 16 < 16 := Nat.mod_lt _ (by decide)
      exact evalIntRV_shl32_exact (bas := .b) (k := 2) ht17 (evalIntRV_const _ _ _ 2) (by decide) (by omega) (by omega)
    have ht52 : evalIntRV rv (threadEnv L cid tid) M₀ gb_t52 = some ((cy : ℤ) * 64) :=
      evalIntRV_shl32_exact (bas := .b) (k := 6) (evalIntRV_env_ctaidY hte) (evalIntRV_const _ _ _ 6) (by decide)
        (by have := d_f.isLt; omega) (by have := d_f.isLt; omega)
    have hp20 := evalIntRV_env_param (rv := rv) hte M₀ F.hload_20; rw [F.hDv_eq] at hp20
    have hsub := evalIntRV_sub32_exact (bas := .s) hp20 ht52 (by have := d_f.isLt; omega) (by omega)
    have hge_d := evalIntRV_setp_s32 (c := .ge) ht51 hsub
    have hlt_d : ((tid % 16 : ℕ) : ℤ) * 4 < (Dv_f sz : ℤ) - (cy : ℤ) * 64 := by have := d_f.isLt; dsimp only [cy, tid]; omega
    simp only [toSigned_w32_of_lt (by have : tid % 16 < 16 := Nat.mod_lt _ (by decide); omega : ((tid % 16 : ℕ) : ℤ) * 4 < 2 ^ 31),
      toSigned_w32_of_lt (by omega : (Dv_f sz : ℤ) - (cy : ℤ) * 64 < 2 ^ 31), Cmp.eval, decide_eq_true_eq,
      show ¬(((tid % 16 : ℕ) : ℤ) * 4 ≥ (Dv_f sz : ℤ) - (cy : ℤ) * 64) by omega, ↓reduceIte] at hge_d
    dsimp only [gb_t55, gb_t54, gb_t53]
    exact (holdsInRV_iff_evalIntRV (evalIntRV_pbin_and h14_e (by rw [evalIntRV_pnot (evalIntRV_pbin_or h50_ge0 hge_d)]))).mpr rfl
  have ⟨ht30, _, ht37, ht64⟩ := gb_eval_t30_t36_t37 (rv := rv) F hte htid_lt b rfl (by omega)
  have ⟨ht66, ht67, ht68⟩ := gb_eval_t68 hc (rv := rv) F hte hgrid
  have hdiv_row : (row : ℤ) / (seq_f sz b : ℤ) = (h_f : ℤ) := by
    dsimp only [row]; push_cast; rw [add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hseq_pos),
      Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt), zero_add]
  have hrem_row : (row : ℤ) % (seq_f sz b : ℤ) = (i_f : ℤ) := by
    dsimp only [row]; push_cast; rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i_f.isLt)]
  rw [hrow_eq, hrem_row] at ht37; rw [hrow_eq, hdiv_row] at ht64
  have hd_ev : evalIntRV rv (threadEnv L cid tid) M₀ (gb_dIdx dOff) = some ((cid.y : ℤ) * 64 + ((tid % 16 : ℕ) : ℤ) * 4 + (dOff : ℤ)) := by
    dsimp only [gb_dIdx]; split_ifs with hk0
    · subst hk0; rw [ht68, Option.some.injEq]; omega
    · have h1 := evalIntRV_add64_exact (bas := .s) (evalIntRV_const _ _ _ (dOff : ℤ)) ht66 (by omega) (by have : tid % 16 < 16 := Nat.mod_lt _ (by decide); omega)
      have h2 := evalIntRV_add64_exact (bas := .s) h1 ht67 (by omega) (by have := d_f.isLt; dsimp only [cid, cy]; omega)
      rw [h2, Option.some.injEq]; omega
  refine ⟨wk, hwk_mem, by rw [hwk_elem], cid, tid, 0, hwk_at, hgrid,
    by rw [hwk_loop]; rfl, by rw [hwk_loop, hwk_guard]; exact h55,
    by rw [hwk_span]; change ((d_f : ℤ) % (span : ℤ)).toNat < span; have := Int.emod_lt_of_pos (d_f : ℤ) (by omega : (0 : ℤ) < span); omega, ?_⟩
  rw [hwk_loop, hwk_elem, hwk_span]
  simp only [LoopSummary.envAt, ViewElem.indicesAtRV, List.mapM, List.mapM.loop, ht30, ht37, ht64, hd_ev,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, bumpLast, runPos,
    List.getLastD, List.getLast?, Option.getD, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Option.some.injEq]
  change [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (cid.y : ℤ) * 64 + ((tid % 16 : ℕ) : ℤ) * 4 + (dOff : ℤ) + ((d_f : ℤ) % (span : ℤ)).toNat] =
    [(b : ℤ), (i_f : ℤ), (h_f : ℤ), (d_f : ℤ)]
  simp only [List.cons.injEq, true_and, and_true]; dsimp only [cid, cy, tid]; omega

end Proofs

end FA_3.FlashAttnFwdCombine.GroupB
