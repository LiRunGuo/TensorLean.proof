import FA3.FlashAttnBwdSm90.e671f468a0.Internal.Structural.Summary
import FA3.FlashAttnBwdSm90.Common
import ProofCore

/-! Context extraction for `FA-3/FlashAttnBwdSm90` (`e671f468a0`, non-GQA, causal, non-det). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 200000
set_option maxHeartbeats 16000000

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Lowering Spec.Numerics Frontend
open PtxSem.Symbolic.Reconstruct.Summary PtxSem.Symbolic.Reconstruct.SummaryTactic
open PtxSem.Symbolic.Reconstruct.TermEquiv PtxSem.Symbolic.Reconstruct.StructuralCert
open PtxSem.Symbolic.Reconstruct.StructuralReplay PtxSem.Symbolic.Reconstruct.StructuralTactic
open FA_3.FlashAttnBwdSm90.Common
open _ZN7cutlass13device_kernelIN5flash11enable_sm90INS1_16FlashAttnBwdSm90INS1_25CollectiveMainloopBwdSm90ILi2ELi2ELi2EN4cute5tupleIJNS5_1CILi1EEES8_S8_EEENS6_IJNS7_ILi64EEENS7_ILi128EEESB_EEENS_10bfloat16_tEfNS_4arch4Sm90ELb1ELb0ELb0ELb0ELb1ELb1ELb0ELb0ELi2ELi1ELi2ELi1ELb0EEENS1_21CollectiveEpilogueBwdISC_SD_SF_Li256ELb0ELb0ELi1EEENS1_25SingleTileBwdLPTSchedulerILb0ELi128ELb1EEEEEEEEEvNT_6ParamsE
open CUDA.flash_attention_3.src.hopper.flash_bwd_kernel_sm90 (FlashAttnBwdSm90_spec)
open CUDA.flash_attention_3.src.hopper.flash (BwdState BatchBwdIn)

namespace FA_3.FlashAttnBwdSm90.e671f468a0.Structural

section StructuralProofs

variable {𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [FloorRing 𝕜]
  [Spec.Transcendental 𝕜]

structure BwdCtx (L : Launch 𝕜) (M₀ : Mem 𝕜) (sz : Sizes) : Prop where
  hntid       : L.ntid = some ⟨384, 1, 1⟩
  hB_pos      : 0 < sz.B
  hHk_pos     : 0 < sz.Hk
  hG_eq1      : sz.G = 1
  hD_le       : sz.D ≤ 128
  hDv_le      : sz.Dv ≤ 128
  hD_mod8     : sz.D % 8 = 0
  hDv_mod8    : sz.Dv % 8 = 0
  hNM_B_H_le  : sz.NM * sz.B * (sz.Hk * sz.G) ≤ 2 ^ 31
  hNN_B_Hk_le : sz.NN * sz.B * sz.Hk ≤ 2 ^ 31
  hgx         : L.nctaid.x = sz.NN * sz.Hk * sz.B
  hgy         : L.nctaid.y = 1
  hgz         : L.nctaid.z = 1
  hload_0     : MemRead.load L.param 0 .w32 = some (.int (paramInt L 0 .w32))
  hload_8     : MemRead.load L.param 8 .w32 = some (.int (paramInt L 8 .w32))
  hload_16    : MemRead.load L.param 16 .w32 = some (.int (paramInt L 16 .w32))
  hload_64    : MemRead.load L.param 64 .w64 = some (.int (paramInt L 64 .w64))
  hload_88    : MemRead.load L.param 88 .w64 = some (.int (paramInt L 88 .w64))
  hload_96    : MemRead.load L.param 96 .w64 = some (.int (paramInt L 96 .w64))
  hload_104   : MemRead.load L.param 104 .w32 = some (.int (paramInt L 104 .w32))
  hload_108   : MemRead.load L.param 108 .w32 = some (.int (paramInt L 108 .w32))
  hload_112   : MemRead.load L.param 112 .w32 = some (.int (paramInt L 112 .w32))
  hload_896   : MemRead.load L.param 896 .w64 = some (.int (paramInt L 896 .w64))
  hload_920   : MemRead.load L.param 920 .w64 = some (.int (paramInt L 920 .w64))
  hload_928   : MemRead.load L.param 928 .w64 = some (.int (paramInt L 928 .w64))
  hload_936   : MemRead.load L.param 936 .w64 = some (.int (paramInt L 936 .w64))
  hload_944   : MemRead.load L.param 944 .w64 = some (.int (paramInt L 944 .w64))
  hload_952   : MemRead.load L.param 952 .w64 = some (.int (paramInt L 952 .w64))
  hload_972   : MemRead.load L.param 972 .w32 = some (.int (paramInt L 972 .w32))
  hload_992   : MemRead.load L.param 992 .w32 = some (.int (paramInt L 992 .w32))
  hload_1000  : MemRead.load L.param 1000 .w64 = some (.int (paramInt L 1000 .w64))
  hload_1088  : MemRead.load L.param 1088 .w64 = some (.int (paramInt L 1088 .w64))
  hload_1096  : MemRead.load L.param 1096 .w32 = some (.int (paramInt L 1096 .w32))
  hload_1100  : MemRead.load L.param 1100 .w32 = some (.int (paramInt L 1100 .w32))
  hload_1112  : MemRead.load L.param 1112 .w64 = some (.int (paramInt L 1112 .w64))
  hload_1120  : MemRead.load L.param 1120 .w64 = some (.int (paramInt L 1120 .w64))
  hload_1128  : MemRead.load L.param 1128 .w64 = some (.int (paramInt L 1128 .w64))
  hload_1136  : MemRead.load L.param 1136 .w64 = some (.int (paramInt L 1136 .w64))
  hload_1148  : MemRead.load L.param 1148 .w32 = some (.int (paramInt L 1148 .w32))
  hload_1160  : MemRead.load L.param 1160 .w64 = some (.int (paramInt L 1160 .w64))
  hload_1168  : MemRead.load L.param 1168 .w64 = some (.int (paramInt L 1168 .w64))
  hload_1176  : MemRead.load L.param 1176 .w64 = some (.int (paramInt L 1176 .w64))
  hload_1708  : MemRead.load L.param 1708 .w32 = some (.int (paramInt L 1708 .w32))
  hload_1720  : MemRead.load L.param 1720 .w32 = some (.int (paramInt L 1720 .w32))
  hload_1724  : MemRead.load L.param 1724 .w32 = some (.int (paramInt L 1724 .w32))
  hload_1728  : MemRead.load L.param 1728 .w32 = some (.int (paramInt L 1728 .w32))
  hload_1732  : MemRead.load L.param 1732 .w32 = some (.int (paramInt L 1732 .w32))
  hload_1736  : MemRead.load L.param 1736 .w32 = some (.int (paramInt L 1736 .w32))
  hload_1740  : MemRead.load L.param 1740 .w32 = some (.int (paramInt L 1740 .w32))
  hload_1744  : MemRead.load L.param 1744 .w32 = some (.int (paramInt L 1744 .w32))
  hload_1748  : MemRead.load L.param 1748 .w32 = some (.int (paramInt L 1748 .w32))
  hload_1752  : MemRead.load L.param 1752 .w32 = some (.int (paramInt L 1752 .w32))
  hload_1756  : MemRead.load L.param 1756 .w32 = some (.int (paramInt L 1756 .w32))
  hload_1760  : MemRead.load L.param 1760 .w32 = some (.int (paramInt L 1760 .w32))
  hload_1764  : MemRead.load L.param 1764 .w32 = some (.int (paramInt L 1764 .w32))
  hload_1768  : MemRead.load L.param 1768 .w32 = some (.int (paramInt L 1768 .w32))
  hint_0      : MemRead.intAt? L.param 0 .w32 = some (paramInt L 0 .w32)
  hint_64     : MemRead.intAt? L.param 64 .w64 = some (paramInt L 64 .w64)
  hint_88     : MemRead.intAt? L.param 88 .w64 = some (paramInt L 88 .w64)
  hint_96     : MemRead.intAt? L.param 96 .w64 = some (paramInt L 96 .w64)
  hint_104    : MemRead.intAt? L.param 104 .w32 = some (paramInt L 104 .w32)
  hint_896    : MemRead.intAt? L.param 896 .w64 = some (paramInt L 896 .w64)
  hint_920    : MemRead.intAt? L.param 920 .w64 = some (paramInt L 920 .w64)
  hint_928    : MemRead.intAt? L.param 928 .w64 = some (paramInt L 928 .w64)
  hint_936    : MemRead.intAt? L.param 936 .w64 = some (paramInt L 936 .w64)
  hint_944    : MemRead.intAt? L.param 944 .w64 = some (paramInt L 944 .w64)
  hint_952    : MemRead.intAt? L.param 952 .w64 = some (paramInt L 952 .w64)
  hint_1000   : MemRead.intAt? L.param 1000 .w64 = some (paramInt L 1000 .w64)
  hint_1088   : MemRead.intAt? L.param 1088 .w64 = some (paramInt L 1088 .w64)
  hint_1112   : MemRead.intAt? L.param 1112 .w64 = some (paramInt L 1112 .w64)
  hint_1120   : MemRead.intAt? L.param 1120 .w64 = some (paramInt L 1120 .w64)
  hint_1128   : MemRead.intAt? L.param 1128 .w64 = some (paramInt L 1128 .w64)
  hint_1136   : MemRead.intAt? L.param 1136 .w64 = some (paramInt L 1136 .w64)
  hint_1160   : MemRead.intAt? L.param 1160 .w64 = some (paramInt L 1160 .w64)
  hint_1168   : MemRead.intAt? L.param 1168 .w64 = some (paramInt L 1168 .w64)
  hint_1176   : MemRead.intAt? L.param 1176 .w64 = some (paramInt L 1176 .w64)
  hp8_eq      : paramInt L 8 .w32 = (sz.Hk : ℤ)
  hp16_eq     : paramInt L 16 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hp972_eq    : paramInt L 972 .w32 = 0
  hp992_eq    : paramInt L 992 .w32 = (sz.B : ℤ)
  hp1096_eq   : paramInt L 1096 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hp1100_eq   : paramInt L 1100 .w32 = (sz.D : ℤ)
  hp1148_eq   : paramInt L 1148 .w32 = (sz.Dv : ℤ)
  hseqq_eq    : ∀ b : Fin sz.B, (sz.seqlen_q b : ℤ) = paramInt L 0 .w32
  hseqq_pos   : 0 < paramInt L 0 .w32
  hseqq_le    : paramInt L 0 .w32 ≤ 1048576
  hseqk_eq    : ∀ b : Fin sz.B, (sz.seqlen_k b : ℤ) = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)
  hseqk_pos   : 0 < sz.seqlen_k ⟨0, hB_pos⟩
  hseqk_le    : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576
  hNM_eq      : (sz.NM : ℤ) = (paramInt L 0 .w32 + 63) / 64
  hNN_eq      : (sz.NN : ℤ) = ((sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) + 127) / 128
  hp104_eq1   : paramInt L 104 .w32 = 1
  hp1708_eq   : paramInt L 1708 .w32 = (sz.NN : ℤ)
  hp1720_eq   : paramInt L 1720 .w32 = (sz.Hk : ℤ)
  hH_lt31     : (sz.Hk : ℤ) < 2 ^ 31
  hB_lt31     : (sz.B : ℤ) < 2 ^ 31
  hp1732_pos  : 1 ≤ paramInt L 1732 .w32
  hp1732_lt31 : paramInt L 1732 .w32 < 2 ^ 31
  hp1744_eq   : paramInt L 1744 .w32 = paramInt L 1732 .w32 * (sz.NN : ℤ)
  hp1744_lt31 : paramInt L 1744 .w32 < 2 ^ 31
  hp1768_eq   : paramInt L 1768 .w32 = ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32
  hp1756_eq   : paramInt L 1756 .w32 =
    if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
    else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32
  hp1724_rng  : 0 ≤ paramInt L 1724 .w32 ∧ paramInt L 1724 .w32 < 2 ^ 32
  hp1728_nn   : 0 ≤ paramInt L 1728 .w32
  hfd_head_s  : 1 < (sz.Hk : ℤ) → paramInt L 1728 .w32 ≤ 32
  hfd_head    : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < (sz.Hk : ℤ) →
    (if (sz.Hk : ℤ) = 1 then n else (n * paramInt L 1724 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1728 .w32).toNat) = n / (sz.Hk : ℤ)
  hp1736_rng  : 0 ≤ paramInt L 1736 .w32 ∧ paramInt L 1736 .w32 < 2 ^ 32
  hp1740_nn   : 0 ≤ paramInt L 1740 .w32
  hfd_l2m_s   : 1 < paramInt L 1732 .w32 → paramInt L 1740 .w32 ≤ 32
  hfd_l2m     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1732 .w32 →
    (if paramInt L 1732 .w32 = 1 then n else (n * paramInt L 1736 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1740 .w32).toNat) = n / paramInt L 1732 .w32
  hp1748_rng  : 0 ≤ paramInt L 1748 .w32 ∧ paramInt L 1748 .w32 < 2 ^ 32
  hp1752_nn   : 0 ≤ paramInt L 1752 .w32
  hfd_l2M_s   : 1 < paramInt L 1744 .w32 → paramInt L 1752 .w32 ≤ 32
  hfd_l2M     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1744 .w32 →
    (if paramInt L 1744 .w32 = 1 then n else (n * paramInt L 1748 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1752 .w32).toNat) = n / paramInt L 1744 .w32
  hp1760_rng  : 0 ≤ paramInt L 1760 .w32 ∧ paramInt L 1760 .w32 < 2 ^ 32
  hp1764_nn   : 0 ≤ paramInt L 1764 .w32
  hfd_l2r_s   : 1 < paramInt L 1756 .w32 → paramInt L 1764 .w32 ≤ 32
  hfd_l2r     : ∀ n : ℤ, 0 ≤ n → n < 2 ^ 31 → 0 < paramInt L 1756 .w32 →
    (if paramInt L 1756 .w32 = 1 then n else (n * paramInt L 1760 .w32 / 2 ^ 32) / 2 ^ (paramInt L 1764 .w32).toNat) = n / paramInt L 1756 .w32
  hshQacc     : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) ∧
                (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  hshLSE      : (MemRead.intAt? L.param 904 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64) ∧
                (MemRead.intAt? L.param 908 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) ∧
                (MemRead.intAt? L.param 912 .w32).map (signedBits .w32) = some (sz.B : ℤ)
  htmQ        : ∃ m s0 s1 s2, TMap4Facts L 128 sz.D (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmdO       : ∃ m s0 s1 s2, TMap4Facts L 320 sz.Dv (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmK        : ∃ m s0 s1 s2, TMap4Facts L 512 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmV        : ∃ m s0 s1 s2, TMap4Facts L 704 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2
  htmdK       : ∃ m s0 s1 s2, TMap4Facts L 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                (m.base : ℤ) = paramInt L 1088 .w64 ∧
                (m.base : ℤ) % 16 = 0 ∧
                ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1112 .w64) ∧
                ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1120 .w64) ∧
                ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1128 .w64)
  htmdV       : ∃ m s0 s1 s2, TMap4Facts L 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
                (m.base : ℤ) = paramInt L 1136 .w64 ∧
                (m.base : ℤ) % 16 = 0 ∧
                ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1160 .w64) ∧
                ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1168 .w64) ∧
                ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1176 .w64)
  hobuf       : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀

theorem hp0_ne : params ≠ [] := by simp [params]
abbrev ptxParam0 : Param := params.head hp0_ne
theorem hp0_mem : ptxParam0 ∈ params := List.head_mem hp0_ne
theorem hp0_find : params.find? (fun q => q.name == ptxParam0.name) = some ptxParam0 := by
  cases hp : params with | nil => exact absurd hp hp0_ne | cons p ps => simp [ptxParam0, hp, List.find?]
theorem hp0_off : ptxParam0.offset = 0 := rfl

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

private theorem eval_tmap_base {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat} {m : TensorMap}
    (hm : L.tmaps off = some m)
    (hb : binding name = some (.tensorMap ptxParam0.name off .base (.pointer (.float .bf16)))) :
    eval binding params L M₀ (Layout.Expr.var name) = some (.pointer (m.base : ℤ) (.float .bf16)) := by
  simp only [Spec.Lowering.eval, srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm,
    Option.bind_eq_bind, Option.bind_some]

private theorem eval_tmap_stride {L : Launch 𝕜} {M₀ : Mem 𝕜} {varName full : String} {off : Nat} {k : Nat} {idx : ℤ}
    {m : TensorMap} {s : Nat}
    (hm : L.tmaps off = some m) (helem : m.elem = .w16) (hs : m.strides[k]? = some s)
    (hfull : (Layout.Expr.get (Layout.Expr.var varName) (Layout.Expr.lit idx)).toString = full)
    (hb : binding full = some (.tensorMap ptxParam0.name off (.stride k 2) (.int .w64 true))) :
    eval binding params L M₀ ((Layout.Expr.var varName).get (Layout.Expr.lit idx)) =
      some (.int ((s : ℤ) / 2)) := by
  have his : (binding full).isSome = true := by rw [hb]; rfl
  have hget : eval binding params L M₀ ((Layout.Expr.var varName).get (Layout.Expr.lit idx)) =
      srcVar binding params L full := by
    simp only [Spec.Lowering.eval, hfull, his, ite_true]
  rw [hget]
  simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add, hm, hs, helem, Width.bytes,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, Int.natCast_ediv]
  rfl

private theorem ptr_mod16_of_align {L : Launch 𝕜} {M₀ : Mem 𝕜} {name : String} {off : Nat}
    (hp : MemRead.intAt? L.param off .w64 = some (paramInt L off .w64))
    (hnn : 0 ≤ paramInt L off .w64)
    (hb : binding name = some (.param ptxParam0.name off (.pointer (.float .bf16))))
    (h : LoweredEvalNz binding params L M₀ (.eq (.mod (.var name) (.lit 16)) (.lit 0))) :
    paramInt L off .w64 % 16 = 0 := by
  have hsrc : srcVar binding params L name = some (.pointer (paramInt L off .w64) (.float .bf16)) := by
    simp only [srcVar, hb, hp0_find, hp0_off, Nat.zero_add,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, show ¬ ((off : ℤ) < 0) by omega, ite_false, hp, Option.map_some]
  obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq h
  simp only [Spec.Lowering.eval, hsrc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Spec.Lowering.intOp, Spec.Lowering.SrcValue.toInt, Option.some.injEq,
    show ¬ ((16 : ℤ) = 0) by decide, ite_false] at hva hvb
  subst hva; subst hvb
  simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
  have htm : (paramInt L off .w64).tmod 16 = paramInt L off .w64 % 16 := Int.tmod_eq_emod_of_nonneg hnn
  omega

theorem extract_bwd_ctx {L : Launch 𝕜} {M₀ : Mem 𝕜} {sz : Sizes}
    {s_st : BwdState 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    {i_in : BatchBwdIn 𝕜 sz.B sz.Hk sz.G sz.D sz.Dv sz.seqlen_q sz.seqlen_k}
    (hL : summary.LaunchFits (memSpec (𝕜 := 𝕜)).block L)
    (hT : TmaMapsFit L) (hM : MemIntFits M₀)
    (hSp : (memSpec (𝕜 := 𝕜)).pre L M₀)
    (hpre : (LoweredSpec.of ((memSpec (𝕜 := 𝕜)).spec sz) params binding L).pre s_st i_in M₀) :
    BwdCtx L M₀ sz := by
  have isIntParam_w_addr : ∀ (off : Nat) (w : Width) (k : Nat) (wr : WriteEventSummary),
      summary.writes[k]? = some wr → usesParamAsInt off w true wr.addr = true → summary.isIntParam off w = true := by
    intro off w k wr hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; right
    rw [List.any_eq_true]; exact ⟨wr, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_w_guard : ∀ (off : Nat) (w : Width) (k : Nat) (wr : WriteEventSummary),
      summary.writes[k]? = some wr → usesParamAsInt off w true wr.guard = true → summary.isIntParam off w = true := by
    intro off w k wr hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; right
    rw [List.any_eq_true]; exact ⟨wr, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_r_addr : ∀ (off : Nat) (w : Width) (k : Nat) (r : ReadEventSummary),
      summary.reads[k]? = some r → usesParamAsInt off w true r.addr = true → summary.isIntParam off w = true := by
    intro off w k r hget h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]; left; left; left
    rw [List.any_eq_true]; exact ⟨r, List.mem_of_getElem? hget, by simp [h]⟩
  have isIntParam_cut_val : ∀ (off : Nat) (w : Width) (k : Nat) (cl : CutLineSummary) (v : SymTerm),
      summary.cutLines[k]? = some cl → v ∈ cl.rawVals → usesParamAsInt off w true v = true →
      summary.isIntParam off w = true := by
    intro off w k cl v hget hv h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true]; left; right
    rw [List.any_eq_true]; refine ⟨cl, List.mem_of_getElem? hget, ?_⟩
    simp [List.any_eq_true]; left; right; exact ⟨v, hv, h⟩
  have isIntParam_cut_hold : ∀ (off : Nat) (w : Width) (k : Nat) (cl : CutLineSummary) (v : SymTerm),
      summary.cutLines[k]? = some cl → v ∈ cl.rawHolds → usesParamAsInt off w true v = true →
      summary.isIntParam off w = true := by
    intro off w k cl v hget hv h
    unfold StructuralSummary.isIntParam
    rw [Bool.or_eq_true, Bool.or_eq_true]; left; right
    rw [List.any_eq_true]; refine ⟨cl, List.mem_of_getElem? hget, ?_⟩
    simp [List.any_eq_true]; right; exact ⟨v, hv, h⟩
  have hpOf : ∀ off w, (off, w) ∈ summary.params → summary.isIntParam off w = true →
      MemRead.load L.param off w = some (.int (paramInt L off w)) ∧
      MemRead.intAt? L.param off w = some (paramInt L off w) ∧
      0 ≤ paramInt L off w ∧ paramInt L off w < 2 ^ w.bits := by
    intro off w hmem hint
    rcases hL.2.2.2.2.2 (off, w) hmem with ⟨hfit, h0, hlt⟩ | ⟨hni, _⟩
    · exact ⟨load_param_of_fits hfit, intAt?_param hfit, h0, hlt⟩
    · exact absurd (hint.symm.trans hni) (by decide)
  have upi_selp_1 : ∀ {off w} {c a b : SymTerm}, usesParamAsInt off w true c = true →
      usesParamAsInt off w true (.app3 .selp c a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.true_or]
  have upi_selp_3 : ∀ {off w} {c a b : SymTerm}, usesParamAsInt off w true b = true →
      usesParamAsInt off w true (.app3 .selp c a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.or_true]
  have upi_pbin_l : ∀ {off w op} {a b : SymTerm}, usesParamAsInt off w true a = true →
      usesParamAsInt off w true (.app2 (.pbin op) a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.true_or]
  have upi_pbin_r : ∀ {off w op} {a b : SymTerm}, usesParamAsInt off w true b = true →
      usesParamAsInt off w true (.app2 (.pbin op) a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.or_true]
  have upi_zcmp_r : ∀ {off w c} {a b : SymTerm}, usesParamAsInt off w true b = true →
      usesParamAsInt off w true (.app2 (.zcmp c) a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.or_true]
  have upi_zbin_r : ∀ {off w op t} {a b : SymTerm}, usesParamAsInt off w true b = true →
      usesParamAsInt off w true (.app2 (.zbin op t) a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.or_true]
  have upi_shr_l : ∀ {off w t} {a b : SymTerm}, usesParamAsInt off w true a = true →
      usesParamAsInt off w true (.app2 (.shr t) a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.true_or]
  have upi_shr_r : ∀ {off w t} {a b : SymTerm}, usesParamAsInt off w true b = true →
      usesParamAsInt off w true (.app2 (.shr t) a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.or_true]
  have upi_ibin_r : ∀ {off w op t} {a b : SymTerm}, usesParamAsInt off w true b = true →
      usesParamAsInt off w true (.app2 (.ibin op t) a b) = true := fun h => by
    simp only [usesParamAsInt, h, Bool.or_true]
  have p0    := hpOf 0    .w32 (by simp [summary]) (isIntParam_w_addr  0    .w32 0 _ rfl (by decide))
  have p8    := hpOf 8    .w32 (by simp [summary]) (isIntParam_cut_val 8    .w32 33 _ t1574 rfl (by simp) (by decide))
  have p16   := hpOf 16   .w32 (by simp [summary]) (isIntParam_w_addr  16   .w32 0 _ rfl (by decide))
  have p64   := hpOf 64   .w64 (by simp [summary]) (isIntParam_w_addr  64   .w64 0 _ rfl (by decide))
  have p88   := hpOf 88   .w64 (by simp [summary]) (isIntParam_w_addr  88   .w64 0 _ rfl (by decide))
  have p96   := hpOf 96   .w64 (by simp [summary]) (isIntParam_w_addr  96   .w64 0 _ rfl (by decide))
  have p104  := hpOf 104  .w32 (by simp [summary]) (isIntParam_r_addr  104  .w32 13 _ rfl (by decide))
  have p108  := hpOf 108  .w32 (by simp [summary]) (isIntParam_r_addr  108  .w32 13 _ rfl (by decide))
  have p112  := hpOf 112  .w32 (by simp [summary]) (isIntParam_r_addr  112  .w32 13 _ rfl (by decide))
  have p896  := hpOf 896  .w64 (by simp [summary]) (isIntParam_r_addr  896  .w64 0 _ rfl (by decide))
  have p920  := hpOf 920  .w64 (by simp [summary]) (isIntParam_r_addr  920  .w64 0 _ rfl (by decide))
  have p928  := hpOf 928  .w64 (by simp [summary]) (isIntParam_r_addr  928  .w64 0 _ rfl (by decide))
  have p936  := hpOf 936  .w64 (by simp [summary]) (isIntParam_r_addr  936  .w64 1 _ rfl (by decide))
  have p944  := hpOf 944  .w64 (by simp [summary]) (isIntParam_r_addr  944  .w64 1 _ rfl (by decide))
  have p952  := hpOf 952  .w64 (by simp [summary]) (isIntParam_r_addr  952  .w64 1 _ rfl (by decide))
  have p972  := hpOf 972  .w32 (by simp [summary]) (isIntParam_w_addr  972  .w32 0 _ rfl (by decide))
  have p992  := hpOf 992  .w32 (by simp [summary]) (isIntParam_cut_hold 992 .w32 7 _ t1559 rfl (by simp)
    (upi_pbin_l (upi_pbin_r (upi_zcmp_r (by decide)))))
  have p1000 := hpOf 1000 .w64 (by simp [summary]) (isIntParam_w_addr  1000 .w64 2 _ rfl (by decide))
  have p1088 := hpOf 1088 .w64 (by simp [summary]) (isIntParam_w_addr  1088 .w64 9 _ rfl (by decide))
  have p1096 := hpOf 1096 .w32 (by simp [summary]) (isIntParam_w_guard 1096 .w32 9 _ rfl (by decide))
  have p1100 := hpOf 1100 .w32 (by simp [summary]) (isIntParam_w_guard 1100 .w32 9 _ rfl (by decide))
  have p1112 := hpOf 1112 .w64 (by simp [summary]) (isIntParam_w_addr  1112 .w64 9 _ rfl (by decide))
  have p1120 := hpOf 1120 .w64 (by simp [summary]) (isIntParam_w_addr  1120 .w64 9 _ rfl (by decide))
  have p1128 := hpOf 1128 .w64 (by simp [summary]) (isIntParam_w_addr  1128 .w64 9 _ rfl (by decide))
  have p1136 := hpOf 1136 .w64 (by simp [summary]) (isIntParam_w_addr  1136 .w64 25 _ rfl (by decide))
  have p1148 := hpOf 1148 .w32 (by simp [summary]) (isIntParam_w_guard 1148 .w32 25 _ rfl (by decide))
  have p1160 := hpOf 1160 .w64 (by simp [summary]) (isIntParam_w_addr  1160 .w64 25 _ rfl (by decide))
  have p1168 := hpOf 1168 .w64 (by simp [summary]) (isIntParam_w_addr  1168 .w64 25 _ rfl (by decide))
  have p1176 := hpOf 1176 .w64 (by simp [summary]) (isIntParam_w_addr  1176 .w64 25 _ rfl (by decide))
  have p1708 := hpOf 1708 .w32 (by simp [summary]) (isIntParam_cut_hold 1708 .w32 2 _ t1541 rfl (by simp)
    (upi_pbin_l (upi_pbin_r (upi_zcmp_r (by decide)))))
  have p1720 := hpOf 1720 .w32 (by simp [summary]) (isIntParam_cut_val 1720 .w32 7 _ t1554 rfl (by simp)
    (upi_selp_1 (by decide)))
  have p1724 := hpOf 1724 .w32 (by simp [summary]) (isIntParam_cut_val 1724 .w32 7 _ t1554 rfl (by simp)
    (upi_selp_3 (upi_shr_l (upi_ibin_r (by decide)))))
  have p1728 := hpOf 1728 .w32 (by simp [summary]) (isIntParam_cut_val 1728 .w32 7 _ t1554 rfl (by simp)
    (upi_selp_3 (upi_shr_r (by decide))))
  have p1732 := hpOf 1732 .w32 (by simp [summary]) (isIntParam_cut_val 1732 .w32 2 _ t1536 rfl (by simp)
    (upi_selp_1 (by decide)))
  have p1736 := hpOf 1736 .w32 (by simp [summary]) (isIntParam_cut_val 1736 .w32 2 _ t1536 rfl (by simp)
    (upi_selp_3 (upi_shr_l (upi_ibin_r (by decide)))))
  have p1740 := hpOf 1740 .w32 (by simp [summary]) (isIntParam_cut_val 1740 .w32 2 _ t1536 rfl (by simp)
    (upi_selp_3 (upi_shr_r (by decide))))
  have p1744 := hpOf 1744 .w32 (by simp [summary]) (isIntParam_cut_val 1744 .w32 0 _ t1530 rfl (by simp)
    (upi_selp_1 (by decide)))
  have p1748 := hpOf 1748 .w32 (by simp [summary]) (isIntParam_cut_val 1748 .w32 0 _ t1530 rfl (by simp)
    (upi_selp_3 (upi_shr_l (upi_ibin_r (by decide)))))
  have p1752 := hpOf 1752 .w32 (by simp [summary]) (isIntParam_cut_val 1752 .w32 0 _ t1530 rfl (by simp)
    (upi_selp_3 (upi_shr_r (by decide))))
  have p1756 := hpOf 1756 .w32 (by simp [summary]) (isIntParam_cut_hold 1756 .w32 2 _ t1541 rfl (by simp)
    (upi_pbin_r (upi_zcmp_r (upi_zbin_r (upi_selp_3 (by decide))))))
  have p1760 := hpOf 1760 .w32 (by simp [summary]) (isIntParam_cut_val 1760 .w32 4 _ t1546 rfl (by simp)
    (upi_selp_3 (upi_shr_l (upi_ibin_r (by decide)))))
  have p1764 := hpOf 1764 .w32 (by simp [summary]) (isIntParam_cut_val 1764 .w32 4 _ t1546 rfl (by simp)
    (upi_selp_3 (upi_shr_r (by decide))))
  have p1768 := hpOf 1768 .w32 (by simp [summary]) (isIntParam_cut_hold 1768 .w32 2 _ t1541 rfl (by simp)
    (upi_pbin_r (upi_zcmp_r (upi_zbin_r (upi_selp_1 (upi_zcmp_r (by decide)))))))
  have hdescs : DescsLaid params binding tensorDescs L := hSp.2.2.2.1
  have hobuf : OutputBuffersPlaced ((memSpec (𝕜 := 𝕜)).spec sz) params binding stateViews L M₀ :=
    (hSp.2.2.2.2.2 sz s_st i_in hpre).2.2.2.2.2.2
  rcases hpre.1 with ⟨_, hD_mod8, hDv_mod8, hNM_B_H_le, hNN_B_Hk_le, _, _, _, _, _, _, _, _, _, _, _, _, _, hsq_bound, hsk_bound⟩
  have hlower := hpre.2
  dsimp only [LoweredSpec.of, MemSpec.of, memSpec, FlashAttnBwdSm90_spec, Spec.Lowering.lower] at hlower
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hlower
  rcases hlower with ⟨_hq, _hk, _hv, hv_seqq, hv_seqk, _hsc, _hscl2, _hscap, _hwl, _hwr,
    _hdo, _hlse, _hdpsum, _hdqacc, _hdkacc, _hdvacc, _hdk, _hdv,
    _hsemq, _hsemkv, hv_pos, _htile, _hvarlen, hv_causal,
    hv_B, hv_Hk, hv_G, hv_D, hv_Dv, hv_NM, hv_NN,
    hv_shapes, _hv_dkvacc_sh, hv_dkv_sh, hv_epout, hv_align, hv_tma_dkv, hv_tma_in, hv_dle,
    _hv_fdm1, _hfdm2, _hv_fdm3, _hhw, hv_sched, hv_fdm4, _hscb, hv_g, _hblk⟩
  clear _hq _hk _hv _hsc _hscl2 _hscap _hwl _hwr _hdo _hlse _hdpsum _hdqacc _hdkacc _hdvacc
    _hdk _hdv _hsemq _hsemkv _htile _hvarlen _hv_dkvacc_sh
    _hv_fdm1 _hfdm2 _hv_fdm3 _hhw _hscb _hblk
  simp only [Spec.Lowering.Tolerance.holds_none, Spec.Shape.forall_index_scalar,
    Spec.Shape.forall_index_dim, Fin.forall_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true,
    Spec.Lowering.absent_nat, Spec.Lowering.absent_bool, Bool.false_eq_true, ite_false,
    Spec.Lowering.Tolerance.elemHolds_none, Spec.Lowering.srcValue_nat, Spec.Lowering.srcValue_bool,
    Spec.Lowering.SrcValue.same_int, Spec.Layout.Expr.getElem_nat_eq,
    Spec.Layout.Expr.add_eq, Spec.Layout.Expr.sub_eq, Spec.Layout.Expr.div_eq,
    Spec.Layout.Expr.mul_eq, Spec.Layout.Expr.ofNat_eq, Spec.Layout.Expr.natCast_eq,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_dle hv_pos hv_causal hv_g hv_shapes hv_dkv_sh hv_epout hv_align hv_tma_dkv hv_tma_in hv_sched hv_fdm4
  dsimp only [Spec.Shape.getElem_eq_at, GetElem.getElem, Spec.Shape.at,
    Spec.Lowering.tensor_nil, Spec.Layout.Expr.ofExtents]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_dle hv_pos hv_causal hv_g hv_shapes hv_dkv_sh hv_epout hv_align hv_tma_dkv hv_tma_in hv_sched hv_fdm4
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
    p0.2.1, p104.2.1, p992.2.1]
    at hv_B hv_Hk hv_G hv_D hv_Dv hv_NM hv_NN hv_g
  have hB_s : signedBits .w32 (paramInt L 992 .w32) = (sz.B : ℤ) := hv_B
  obtain ⟨hB_lt31', hp992_eq⟩ := signedBits_eq_of_nonneg p992.2.2.1 p992.2.2.2 (Nat.cast_nonneg _) hB_s
  have hB_lt31 : (sz.B : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hB_lt31'; omega
  obtain ⟨r24, hr24, hs24⟩ := opt_map_signed_eq_int hv_Hk
  obtain ⟨r4, hr4, hs4⟩ := opt_map_signed_eq_int hv_D
  obtain ⟨r36, hr36, hs36⟩ := opt_map_signed_eq_int hv_Dv
  have hG_s : signedBits .w32 (paramInt L 104 .w32) = (sz.G : ℤ) := hv_G
  obtain ⟨_, hG_raw⟩ := signedBits_eq_of_nonneg p104.2.2.1 p104.2.2.2 (Nat.cast_nonneg _) hG_s
  simp only [ite_true] at hv_pos hv_dle hv_shapes hv_tma_in hv_causal hv_sched hv_fdm4 hv_epout
  structural_split_ands hv_pos => [hpos0, hpos1, hpos2, hpos3]
  structural_split_ands hv_dle => [hdle0, hdle1]
  have ev_lit0 : eval binding params L M₀ (Layout.Expr.lit 0) = some (.int 0) := rfl
  have ev_lit1 : eval binding params L M₀ (Layout.Expr.lit 1) = some (.int 1) := rfl
  have ev_tile2 : eval binding params L M₀ ((Layout.Expr.var "CollectiveMainloop.TileShape_MNK").get (Layout.Expr.lit 2)) = some (.int 128) := by
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, String.reduceAppend, ite_true]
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
      p992.2.1, Option.map_some, hB_s]
  have hseqq_s_pos : 0 < signedBits .w32 (paramInt L 0 .w32) := loweredEvalNz_lt_int hpos0 ev_lit0 ev_Q0_raw
  have hseqq_eq_raw : signedBits .w32 (paramInt L 0 .w32) = paramInt L 0 .w32 := by
    unfold signedBits at hseqq_s_pos ⊢; split_ifs at hseqq_s_pos ⊢ <;> omega
  have hseqq_pos : 0 < paramInt L 0 .w32 := by omega
  have hD_le : sz.D ≤ 128 := by have := loweredEvalNz_le_int hdle0 ev_Q1 ev_tile2; omega
  have hDv_le : sz.Dv ≤ 128 := by have := loweredEvalNz_le_int hdle1 ev_V1 ev_tile2; omega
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
    simp only [p16.2.1, Option.map_some, Option.bind_some, Option.some.injEq, SrcValue.int.injEq,
      SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, hseqk_eq_raw] at hv_NN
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
  -- Non-GQA epilogue ptr_dK ≠ 0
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
  have hdkv_cond : LoweredEvalNz binding params L M₀ (Layout.Expr.var "epilogue.ptr_dK") :=
    ⟨.pointer (paramInt L 1088 .w64) (.float .bf16), by
      simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
        String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
        Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_false, p1088.2.1, Option.map_some],
      paramInt L 1088 .w64, rfl, hp1088_nz⟩
  have hvarlen_zero : eval binding params L M₀ (Layout.Expr.var "Varlen") = some (.int 0) := by
    simp only [Spec.Lowering.eval, ↓reduceSrcVarFast, srcVarFromOpt]
  have hv_dkv_sh' := loweredHolds_ite_nz hdkv_cond hv_dkv_sh
  have hv_align' := loweredHolds_ite_nz hdkv_cond hv_align
  have hv_tma_dkv' := loweredHolds_ite_zero hvarlen_zero (loweredHolds_ite_nz hdkv_cond hv_tma_dkv)
  clear hv_dkv_sh hv_align hv_tma_dkv hv_epout
  simp only [ite_true] at hv_dkv_sh' hv_align' hv_tma_dkv'
  structural_split_ands hv_dkv_sh' => [hQ2_eq_K2, hshdK0, hshdK1, hshdK2, hshdK3, hshdV0, hshdV1, hshdV2, hshdV3]
  structural_split_ands hv_align' => [hal_pK, _hal_sK0, _hal_sK2, _hal_sK3, hal_pV, _hal_sV0, _hal_sV2, _hal_sV3]
  structural_split_ands hv_shapes => [hQ2_mul, hQ3_eq_B, hshK1, hshK3, hshV0, hshV2, hshV3,
    hshdO0, hshdO1, hshdO2, hshdO3, hshLSE0, hshLSE1, hshLSE2, hshQacc0, hshQacc1, hshQacc2, _, _]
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
  have hp104_eq1 : paramInt L 104 .w32 = 1 := by omega
  have hB_pos : 0 < sz.B := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hQ3_eq_B ev_B
    simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr12, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; omega
  -- Extract LPT scheduler equations (offsets 1704..1768)
  obtain ⟨_, hv_sched_c⟩ := loweredHolds_and_nz hv_sched
  have hv_sched_c' := loweredEvalNz_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_sched_c
  obtain ⟨hs_tot, hv_sched_c1⟩ := loweredEvalNz_and hv_sched_c'
  obtain ⟨hs_blk, hv_sched_c2⟩ := loweredEvalNz_and hv_sched_c1
  obtain ⟨hs_head, hv_sched_c3⟩ := loweredEvalNz_and hv_sched_c2
  obtain ⟨hs_l2m_pos, hv_sched_c4⟩ := loweredEvalNz_and hv_sched_c3
  obtain ⟨hs_l2M, hv_sched_c5⟩ := loweredEvalNz_and hv_sched_c4
  obtain ⟨hs_q, hs_l2r⟩ := loweredEvalNz_and hv_sched_c5
  have htot_eq : ∃ r1704, MemRead.intAt? L.param 1704 .w32 = some r1704 ∧
      signedBits .w32 r1704 = (sz.NN : ℤ) * (sz.Hk : ℤ) * (sz.B : ℤ) := by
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
  obtain ⟨r1704, hr1704, hs1704⟩ := htot_eq
  have hgx : L.nctaid.x = sz.NN * sz.Hk * sz.B := by
    have hgx' := hv_g.1
    simp only [not_false_eq_true, ite_true, hr1704, hs1704, Option.map_some, Option.bind_some, Option.some.injEq,
      SrcValue.int.injEq, SrcValue.toInt, reduceCtorEq, false_and, exists_false, or_false, ne_eq,
      not_true_eq_false, ite_false, Spec.Lowering.ite_one_zero_eq_one] at hgx'
    exact_mod_cast (show (L.nctaid.x : ℤ) = ((sz.NN * sz.Hk * sz.B : ℕ) : ℤ) by push_cast at hgx' ⊢; exact hgx')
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
  have hp1708_s : signedBits .w32 (paramInt L 1708 .w32) = (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_blk
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.add, Spec.Lowering.SrcValue.sub,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceSub, Int.reduceLT, Int.reduceToNat,
      ite_true, ite_false, p1708.2.1, p16.2.1, Option.map_some, hseqk_eq_raw] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : (paramInt L 16 .w32 + 128 - 1).tdiv 128 = (sz.NN : ℤ) := by
      rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
    omega
  have hp1708_eq : paramInt L 1708 .w32 = (sz.NN : ℤ) :=
    (signedBits_eq_of_nonneg p1708.2.2.1 p1708.2.2.2 (Nat.cast_nonneg _) hp1708_s).2
  have hp1720_s : signedBits .w32 (paramInt L 1720 .w32) = (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hs_head ev_Q2
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1720.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza; exact hza
  obtain ⟨hH_lt31', hp1720_eq⟩ := signedBits_eq_of_nonneg p1720.2.2.1 p1720.2.2.2 (Nat.cast_nonneg _) hp1720_s
  have hH_lt31 : (sz.Hk : ℤ) < 2 ^ 31 := by simp only [Width.bits] at hH_lt31'; omega
  have ev_l2m_raw : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") =
      some (.int (signedBits .w32 (paramInt L 1732 .w32))) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
      Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1732.2.1, Option.map_some]
  have hp1732_s_pos : 1 ≤ signedBits .w32 (paramInt L 1732 .w32) := loweredEvalNz_le_int hs_l2m_pos ev_lit1 ev_l2m_raw
  have hp1732_s_eq : signedBits .w32 (paramInt L 1732 .w32) = paramInt L 1732 .w32 := by
    unfold signedBits at hp1732_s_pos ⊢; split_ifs at hp1732_s_pos ⊢ <;> omega
  have hp1732_pos : 1 ≤ paramInt L 1732 .w32 := by omega
  have hp1732_lt31 : paramInt L 1732 .w32 < 2 ^ 31 := by
    have hlt32 := p1732.2.2.2
    unfold signedBits at hp1732_s_pos; simp only [Width.bits] at hp1732_s_pos hlt32
    split_ifs at hp1732_s_pos <;> omega
  have hp1744_s : signedBits .w32 (paramInt L 1744 .w32) = paramInt L 1732 .w32 * (sz.NN : ℤ) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2M
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1744.2.1, p1732.2.1, p1708.2.1, Option.map_some,
      hp1732_s_eq, hp1708_s] at hva hvb
    rcases Option.some.inj hva with rfl; rcases Option.some.inj hvb with rfl
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; rw [hza, ← hzb]
  obtain ⟨hp1744_lt31', hp1744_eq⟩ := signedBits_eq_of_nonneg p1744.2.2.1 p1744.2.2.2 (mul_nonneg p1732.2.2.1 (Nat.cast_nonneg _)) hp1744_s
  have hp1744_lt31 : paramInt L 1744 .w32 < 2 ^ 31 := by simp only [Width.bits] at hp1744_lt31'; omega
  have hp1768_eq : paramInt L 1768 .w32 = ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_q
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1768.2.1, hr8, p992.2.1, p1732.2.1,
      Option.map_some, hs8, hB_s, hp1732_s_eq, show paramInt L 1732 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva; subst hvb
    simp only [SrcValue.toInt, Option.some.injEq] at hza hzb
    have htd : ((sz.Hk : ℤ) * (sz.B : ℤ)).tdiv (paramInt L 1732 .w32) =
        ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 :=
      Int.tdiv_eq_ediv_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hnn : 0 ≤ ((sz.Hk : ℤ) * (sz.B : ℤ)) / paramInt L 1732 .w32 :=
      Int.ediv_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by omega)
    exact (signedBits_eq_of_nonneg p1768.2.2.1 p1768.2.2.2 hnn (by rw [hza, ← hzb, htd])).2
  have hp1756_s : signedBits .w32 (paramInt L 1756 .w32) =
      if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
      else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hs_l2r
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
      params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
      Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.cmpOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1756.2.1, hr8, p992.2.1, p1732.2.1,
      Option.map_some, hs8, hB_s, hp1732_s_eq, show paramInt L 1732 .w32 ≠ 0 by omega, not_false_eq_true,
      SrcValue.toInt, Option.some.injEq] at hva hvb
    subst hva
    simp only [SrcValue.toInt, Option.some.injEq] at hza
    have htm : ((sz.Hk : ℤ) * (sz.B : ℤ)).tmod (paramInt L 1732 .w32) =
        ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 :=
      Int.tmod_eq_emod_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [htm] at hvb
    by_cases hm0 : ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0
    · simp only [hm0, ite_true] at hvb ⊢
      rw [if_pos (by omega : (1 : ℤ) ≠ 0)] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb; omega
    · simp only [hm0, ite_false, ne_eq, not_true_eq_false, Option.some.injEq] at hvb ⊢
      subst hvb; simp only [SrcValue.toInt, Option.some.injEq] at hzb; rw [hza, ← hzb]
  have hp1756_nn : 0 ≤ (if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
      else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32) := by
    split_ifs
    · omega
    · exact Int.emod_nonneg _ (by omega)
  have hp1756_eq : paramInt L 1756 .w32 =
      if ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 = 0 then 1
      else ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 :=
    (signedBits_eq_of_nonneg p1756.2.2.1 p1756.2.2.2 hp1756_nn hp1756_s).2
  -- Extract 4 scheduler fastDivmods
  have hv_fdm4' := loweredHolds_ite_nz ⟨.int 1, rfl, 1, rfl, by omega⟩ hv_fdm4
  structural_split_ands hv_fdm4' => [_hfd_blk, hfd_head_raw, hfd_l2m_raw, hfd_l2M_raw, hfd_l2r_raw]
  have ev_hd_d : eval binding params L M₀ (.var "scheduler.head_divmod.divisor") = some (.int (sz.Hk : ℤ)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1720.2.1, Option.map_some, hp1720_s]
  have ev_hd_m : eval binding params L M₀ (.var "scheduler.head_divmod.multiplier") = some (.int (paramInt L 1724 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1724.2.1, Option.map_some]
  have ev_hd_s : eval binding params L M₀ (.var "scheduler.head_divmod.shift_right") = some (.int (paramInt L 1728 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1728.2.1, Option.map_some]
  have ev_l2m_d : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.divisor") = some (.int (paramInt L 1732 .w32)) := by
    rw [ev_l2m_raw, hp1732_s_eq]
  have ev_l2m_m : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.multiplier") = some (.int (paramInt L 1736 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1736.2.1, Option.map_some]
  have ev_l2m_s : eval binding params L M₀ (.var "scheduler.l2_minor_divmod.shift_right") = some (.int (paramInt L 1740 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1740.2.1, Option.map_some]
  have ev_l2M_d : eval binding params L M₀ (.var "scheduler.l2_major_divmod.divisor") = some (.int (paramInt L 1744 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1744.2.1, Option.map_some, hp1744_s, ← hp1744_eq]
  have ev_l2M_m : eval binding params L M₀ (.var "scheduler.l2_major_divmod.multiplier") = some (.int (paramInt L 1748 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1748.2.1, Option.map_some]
  have ev_l2M_s : eval binding params L M₀ (.var "scheduler.l2_major_divmod.shift_right") = some (.int (paramInt L 1752 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1752.2.1, Option.map_some]
  have ev_l2r_d : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.divisor") = some (.int (paramInt L 1756 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
      p1756.2.1, Option.map_some, hp1756_s, ← hp1756_eq]
  have ev_l2r_m : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.multiplier") = some (.int (paramInt L 1760 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1760.2.1, Option.map_some]
  have ev_l2r_s : eval binding params L M₀ (.var "scheduler.l2_minor_residual_divmod.shift_right") = some (.int (paramInt L 1764 .w32)) := by
    simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt, params, List.find?,
      String.reduceBEq, Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth,
      Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat,
      zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, Bool.false_eq_true, ite_true, ite_false,
      p1764.2.1, Option.map_some]
  obtain ⟨hfd_head_s, hfd_head⟩ := loweredEvalNz_fastDivmod ev_hd_d ev_hd_m ev_hd_s p1728.2.2.1 (by omega) hfd_head_raw
  obtain ⟨hfd_l2m_s, hfd_l2m⟩ := loweredEvalNz_fastDivmod ev_l2m_d ev_l2m_m ev_l2m_s p1740.2.2.1 (by omega) hfd_l2m_raw
  obtain ⟨hfd_l2M_s, hfd_l2M⟩ := loweredEvalNz_fastDivmod ev_l2M_d ev_l2M_m ev_l2M_s p1752.2.2.1 (by omega) hfd_l2M_raw
  have hp1756_lt31 : paramInt L 1756 .w32 < 2 ^ 31 := by
    rw [hp1756_eq]; split_ifs
    · omega
    · have : ((sz.Hk : ℤ) * (sz.B : ℤ)) % paramInt L 1732 .w32 < paramInt L 1732 .w32 :=
        Int.emod_lt_of_pos _ (by omega)
      omega
  obtain ⟨hfd_l2r_s, hfd_l2r⟩ := loweredEvalNz_fastDivmod ev_l2r_d ev_l2r_m ev_l2r_s p1764.2.2.1 (by omega) hfd_l2r_raw
  -- seqlen_q / seqlen_k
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
  have hseqk0_eq : (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) = paramInt L 16 .w32 := hseqk_r16 ⟨0, hB_pos⟩
  have hseqq0_eq : (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ) = paramInt L 0 .w32 := hseqq_eq ⟨0, hB_pos⟩
  have hseqq_le : paramInt L 0 .w32 ≤ 1048576 := by have := (hsq_bound ⟨0, hB_pos⟩).2; omega
  have hseqk_pos : 0 < sz.seqlen_k ⟨0, hB_pos⟩ := by omega
  have hseqk_le : sz.seqlen_k ⟨0, hB_pos⟩ ≤ 1048576 := (hsk_bound ⟨0, hB_pos⟩).2
  have ev_Q0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_Q").get (Layout.Expr.lit 0)) =
      some (.int (sz.seqlen_q ⟨0, hB_pos⟩ : ℤ)) := by rw [ev_Q0_raw, hseqq_eq_raw, ← hseqq0_eq]
  have ev_K0 : eval binding params L M₀ ((Layout.Expr.var "mainloop.shape_K").get (Layout.Expr.lit 0)) =
      some (.int (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ)) := by rw [ev_K0_raw, ← hseqk0_eq]
  -- Epilogue dK/dV shape params (1096, 1100, 1148)
  have hp1096_eq : paramInt L 1096 .w32 = (sz.seqlen_k ⟨0, hB_pos⟩ : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshdK0 ev_K0
    simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1096.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p1096.2.2.1 p1096.2.2.2 (Nat.cast_nonneg _) hza).2
  have hp1100_eq : paramInt L 1100 .w32 = (sz.D : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshdK1 ev_Q1
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1100.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p1100.2.2.1 p1100.2.2.2 (Nat.cast_nonneg _) hza).2
  have hp1148_eq : paramInt L 1148 .w32 = (sz.Dv : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshdV1 ev_V1
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend,
      Frontend.Param.name, Frontend.Param.offset, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, p1148.2.1, Option.map_some] at hva
    rcases Option.some.inj hva with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza
    exact (signedBits_eq_of_nonneg p1148.2.2.1 p1148.2.2.2 (Nat.cast_nonneg _) hza).2
  -- LSE & dQaccum shapes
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
  have hshLSE0_eq : (MemRead.intAt? L.param 904 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64) := by
    simp [hr904, hs904]
  have hshLSE1_eq : (MemRead.intAt? L.param 908 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshLSE1 ev_Q2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshLSE2_eq : (MemRead.intAt? L.param 912 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshLSE2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshQacc0_eq : (MemRead.intAt? L.param 72 .w32).map (signedBits .w32) = some ((sz.NM : ℤ) * 64 * 128) := by
    obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq hshQacc0
    simp only [expr_get_lit0, expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
      Spec.Lowering.intOp, Spec.Lowering.SrcValue.mul, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast,
      Int.reduceLT, Int.reduceToNat, ite_true, ite_false, hr904, Option.map_some, hs904] at hva hvb
    rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hzb
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs, hzb]
  have hshQacc1_eq : (MemRead.intAt? L.param 76 .w32).map (signedBits .w32) = some (sz.Hk : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc1 ev_Q2
    simp only [expr_get_lit1, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  have hshQacc2_eq : (MemRead.intAt? L.param 80 .w32).map (signedBits .w32) = some (sz.B : ℤ) := by
    obtain ⟨va, hva, hza⟩ := loweredEvalNz_eq_left_int hshQacc2 ev_B
    simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast,
      srcVarFromOpt, params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset, Nat.zero_add, zero_add, Nat.cast_zero, Nat.cast_ofNat, Int.reduceAdd, Spec.Lowering.read_eq,
      Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int, Option.bind_eq_bind, Option.bind_some,
      Int.natCast_add, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false] at hva
    obtain ⟨r, hr, hs⟩ := intAt_signed_of_eq hva hza; simp [hr, hs]
  -- TMA descriptors
  have desc_of : ∀ (name : String) (off : Nat) (box : List Nat),
      (∃ td, (name, td) ∈ tensorDescs ∧ td.box = box) →
      ∀ ptxName, ptxName = ptxParam0.name → binding name = some (.tensorMap ptxName off .base (.pointer (.float .bf16))) →
      ∃ m, L.tmaps off = some m ∧ m.elem = .w16 ∧ m.box = box := by
    intro name off box ⟨td, hmem, htd⟩ ptxName hpn hbind
    obtain ⟨m, hm, helem, hbox, _⟩ := hdescs (name, td) hmem ptxName off (.float .bf16) hbind ptxParam0 hp0_mem hpn.symm
    rw [hp0_off, Nat.zero_add] at hm
    simp only [Spec.Lowering.SrcType.ptxWidth, FloatFormat.regWidth?, FloatFormat.bf16, Option.some.injEq] at helem
    exact ⟨m, hm, helem.symm, hbox.trans htd⟩
  structural_split_ands hv_tma_in => [tQ0, tQ1, tQ2, tQ3, tdO0, tdO1, tdO2, tdO3, tK0, tK1, tK2, tK3, tV0, tV1, tV2, tV3]
  structural_split_ands hv_tma_dkv' => [tdKb, tdKs1, tdKs2, tdKs3, tdVb, tdVs1, tdVs2, tdVs3,
    tdK0, tdK1, tdK2, tdK3, tdV0, tdV1, tdV2, tdV3]
  have htmQ : ∃ m s0 s1 s2, TMap4Facts L 128 sz.D (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_Q" 128 [64, 64, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_Q") (full := "mainloop.tma_load_Q.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq tQ0 ev0 ev_Q1) (tmap_dim_of_eq tQ1 ev1 ev_Q0)
      (tmap_dim_of_eq tQ2 ev2 ev_Q2) (tmap_dim_of_eq2 tQ3 hQ3_eq_B ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmdO : ∃ m s0 s1 s2, TMap4Facts L 320 sz.Dv (sz.seqlen_q ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_dO" 320 [64, 64, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_dO") (full := "mainloop.tma_load_dO.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdO0 hshdO1 ev0 ev_V1) (tmap_dim_of_eq2 tdO1 hshdO0 ev1 ev_Q0)
      (tmap_dim_of_eq2 tdO2 hshdO2 ev2 ev_Q2) (tmap_dim_of_eq2 tdO3 hshdO3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmK : ∃ m s0 s1 s2, TMap4Facts L 512 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_K" 512 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_K") (full := "mainloop.tma_load_K.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tK0 hshK1 ev0 ev_Q1) (tmap_dim_of_eq tK1 ev1 ev_K0)
      (tmap_dim_of_eq tK2 ev2 ev_K2) (tmap_dim_of_eq2 tK3 hshK3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have htmV : ∃ m s0 s1 s2, TMap4Facts L 704 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "mainloop.tma_load_V" 704 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "mainloop.tma_load_V") (full := "mainloop.tma_load_V.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq tV0 ev0 ev_V1) (tmap_dim_of_eq2 tV1 hshV0 ev1 ev_K0)
      (tmap_dim_of_eq2 tV2 hshV2 ev2 ev_K2) (tmap_dim_of_eq2 tV3 hshV3 ev3 ev_B)
    exact ⟨m, s0, s1, s2, htf⟩
  have hp1088_m16 : paramInt L 1088 .w64 % 16 = 0 :=
    ptr_mod16_of_align p1088.2.1 p1088.2.2.1 (by structural_binding_eq) hal_pK
  have hp1136_m16 : paramInt L 1136 .w64 % 16 = 0 :=
    ptr_mod16_of_align p1136.2.1 p1136.2.2.1 (by structural_binding_eq) hal_pV
  have htmdK : ∃ m s0 s1 s2, TMap4Facts L 1216 sz.D (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
      (m.base : ℤ) = paramInt L 1088 .w64 ∧ (m.base : ℤ) % 16 = 0 ∧
      ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1112 .w64) ∧
      ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1120 .w64) ∧
      ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1128 .w64) := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dK" 1216 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dK") (full := "epilogue.tma_store_dK.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdK0 hshdK1 ev0 ev_Q1) (tmap_dim_of_eq2 tdK1 hshdK0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdK2 hshdK2 ev2 ev_Q2) (tmap_dim_of_eq2 tdK3 hshdK3 ev3 ev_B)
    have hbase_eq : (m.base : ℤ) = paramInt L 1088 .w64 := by
      have evb := eval_tmap_base (M₀ := M₀) (name := "epilogue.tma_store_dK") hm (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKb
      rw [evb] at hva; rcases Option.some.inj hva with rfl
      simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1088.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs0_eq : ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1112 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dK.stride") (idx := 1)
        (full := "epilogue.tma_store_dK.stride[1]") (k := 0) (s := s0) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKs1
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1112.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs1_eq : ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1120 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dK.stride") (idx := 2)
        (full := "epilogue.tma_store_dK.stride[2]") (k := 1) (s := s1) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKs2
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1120.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs2_eq : ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1128 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dK.stride") (idx := 3)
        (full := "epilogue.tma_store_dK.stride[3]") (k := 2) (s := s2) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdKs3
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1128.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    exact ⟨m, s0, s1, s2, htf, hbase_eq, by rw [hbase_eq]; exact hp1088_m16, hs0_eq, hs1_eq, hs2_eq⟩
  have htmdV : ∃ m s0 s1 s2, TMap4Facts L 1408 sz.Dv (sz.seqlen_k ⟨0, hB_pos⟩) sz.Hk sz.B m s0 s1 s2 ∧
      (m.base : ℤ) = paramInt L 1136 .w64 ∧ (m.base : ℤ) % 16 = 0 ∧
      ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1160 .w64) ∧
      ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1168 .w64) ∧
      ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1176 .w64) := by
    obtain ⟨m, hm, helem, hbox⟩ := desc_of "epilogue.tma_store_dV" 1408 [64, 128, 1, 1] (by simp [tensorDescs]) _ rfl (by structural_binding_eq)
    have ev0 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[0]") (k := 0) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev1 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[1]") (k := 1) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev2 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[2]") (k := 2) (M₀ := M₀) hm rfl (by structural_binding_eq)
    have ev3 := eval_tmap_dim (name := "epilogue.tma_store_dV") (full := "epilogue.tma_store_dV.dim[3]") (k := 3) (M₀ := M₀) hm rfl (by structural_binding_eq)
    obtain ⟨s0, s1, s2, htf⟩ := extract_tmap4W_of_box4 hT hm helem (by rw [hbox]; rfl)
      (tmap_dim_of_eq2 tdV0 hshdV1 ev0 ev_V1) (tmap_dim_of_eq2 tdV1 hshdV0 ev1 ev_K0)
      (tmap_dim_of_eq2 tdV2 hshdV2 ev2 ev_Q2) (tmap_dim_of_eq2 tdV3 hshdV3 ev3 ev_B)
    have hbase_eq : (m.base : ℤ) = paramInt L 1136 .w64 := by
      have evb := eval_tmap_base (M₀ := M₀) (name := "epilogue.tma_store_dV") hm (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVb
      rw [evb] at hva; rcases Option.some.inj hva with rfl
      simp only [Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_pointer,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1136.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs0_eq : ((s0 : ℤ) / 2) = signedBits .w64 (paramInt L 1160 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dV.stride") (idx := 1)
        (full := "epilogue.tma_store_dV.stride[1]") (k := 0) (s := s0) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVs1
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit0, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1160.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs1_eq : ((s1 : ℤ) / 2) = signedBits .w64 (paramInt L 1168 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dV.stride") (idx := 2)
        (full := "epilogue.tma_store_dV.stride[2]") (k := 1) (s := s1) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVs2
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit2, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1168.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    have hs2_eq : ((s2 : ℤ) / 2) = signedBits .w64 (paramInt L 1176 .w64) := by
      have evs := eval_tmap_stride (M₀ := M₀) (varName := "epilogue.tma_store_dV.stride") (idx := 3)
        (full := "epilogue.tma_store_dV.stride[3]") (k := 2) (s := s2) hm helem (by rw [htf.hstr]; rfl) rfl (by structural_binding_eq)
      obtain ⟨va, vb, z, hva, hvb, hza, hzb⟩ := loweredEvalNz_eq tdVs3
      rw [evs] at hva; rcases Option.some.inj hva with rfl
      simp only [expr_get_lit3, Spec.Lowering.eval, ↓reduceBindingIsSome, ↓reduceSrcVarFast, srcVarFromOpt,
        params, List.find?, String.reduceBEq, String.reduceAppend, Frontend.Param.name, Frontend.Param.offset,
        Spec.Lowering.read_eq, Spec.Lowering.SrcType.ptxWidth, Spec.Lowering.load_bind_decode_int,
        Option.bind_eq_bind, Option.bind_some, Int.natCast_add, Nat.cast_zero, Nat.cast_ofNat, zero_add,
        Int.ofNat_eq_natCast, Int.toNat_natCast, Int.reduceLT, Int.reduceToNat, ite_true, ite_false,
        p1176.2.1, Option.map_some] at hvb
      rcases Option.some.inj hvb with rfl; simp only [SrcValue.toInt, Option.some.injEq] at hza hzb; omega
    exact ⟨m, s0, s1, s2, htf, hbase_eq, by rw [hbase_eq]; exact hp1136_m16, hs0_eq, hs1_eq, hs2_eq⟩
  have hp8_eq : paramInt L 8 .w32 = (sz.Hk : ℤ) := by
    rw [p8.2.1, Option.some.injEq] at hr8; subst hr8
    have h1 := (signedBits_eq_of_nonneg p8.2.2.1 p8.2.2.2 (Nat.cast_nonneg _) hs8).2
    simpa [hG_eq1] using h1
  exact {
    hntid := hL.1
    hB_pos, hHk_pos, hG_eq1, hD_le, hDv_le, hD_mod8, hDv_mod8, hNM_B_H_le, hNN_B_Hk_le, hgx, hgy, hgz
    hload_0 := p0.1, hload_8 := p8.1, hload_16 := p16.1, hload_64 := p64.1, hload_88 := p88.1, hload_96 := p96.1
    hload_104 := p104.1, hload_108 := p108.1, hload_112 := p112.1
    hload_896 := p896.1, hload_920 := p920.1, hload_928 := p928.1
    hload_936 := p936.1, hload_944 := p944.1, hload_952 := p952.1
    hload_972 := p972.1, hload_992 := p992.1, hload_1000 := p1000.1
    hload_1088 := p1088.1, hload_1096 := p1096.1, hload_1100 := p1100.1
    hload_1112 := p1112.1, hload_1120 := p1120.1, hload_1128 := p1128.1
    hload_1136 := p1136.1, hload_1148 := p1148.1
    hload_1160 := p1160.1, hload_1168 := p1168.1, hload_1176 := p1176.1
    hload_1708 := p1708.1, hload_1720 := p1720.1, hload_1724 := p1724.1, hload_1728 := p1728.1
    hload_1732 := p1732.1, hload_1736 := p1736.1, hload_1740 := p1740.1
    hload_1744 := p1744.1, hload_1748 := p1748.1, hload_1752 := p1752.1
    hload_1756 := p1756.1, hload_1760 := p1760.1, hload_1764 := p1764.1, hload_1768 := p1768.1
    hint_0 := p0.2.1, hint_64 := p64.2.1, hint_88 := p88.2.1, hint_96 := p96.2.1
    hint_104 := p104.2.1, hint_896 := p896.2.1, hint_920 := p920.2.1, hint_928 := p928.2.1
    hint_936 := p936.2.1, hint_944 := p944.2.1, hint_952 := p952.2.1, hint_1000 := p1000.2.1
    hint_1088 := p1088.2.1, hint_1112 := p1112.2.1, hint_1120 := p1120.2.1, hint_1128 := p1128.2.1
    hint_1136 := p1136.2.1, hint_1160 := p1160.2.1, hint_1168 := p1168.2.1, hint_1176 := p1176.2.1
    hp8_eq, hp16_eq := hseqk0_eq.symm
    hp972_eq, hp992_eq, hp1096_eq, hp1100_eq, hp1148_eq
    hseqq_eq, hseqq_pos, hseqq_le
    hseqk_eq := fun b => by rw [hseqk_r16 b, ← hseqk0_eq]
    hseqk_pos, hseqk_le
    hNM_eq
    hNN_eq := by rw [hNN_eq_raw, ← hseqk0_eq]
    hp104_eq1
    hp1708_eq, hp1720_eq, hH_lt31, hB_lt31
    hp1732_pos, hp1732_lt31, hp1744_eq, hp1744_lt31, hp1768_eq, hp1756_eq
    hp1724_rng := ⟨p1724.2.2.1, p1724.2.2.2⟩
    hp1728_nn := p1728.2.2.1
    hfd_head_s, hfd_head
    hp1736_rng := ⟨p1736.2.2.1, p1736.2.2.2⟩
    hp1740_nn := p1740.2.2.1
    hfd_l2m_s, hfd_l2m
    hp1748_rng := ⟨p1748.2.2.1, p1748.2.2.2⟩
    hp1752_nn := p1752.2.2.1
    hfd_l2M_s, hfd_l2M
    hp1760_rng := ⟨p1760.2.2.1, p1760.2.2.2⟩
    hp1764_nn := p1764.2.2.1
    hfd_l2r_s, hfd_l2r
    hshQacc := ⟨hshQacc0_eq, hshQacc1_eq, hshQacc2_eq⟩
    hshLSE := ⟨hshLSE0_eq, hshLSE1_eq, hshLSE2_eq⟩
    htmQ, htmdO, htmK, htmV, htmdK, htmdV
    hobuf
  }

end StructuralProofs

end FA_3.FlashAttnBwdSm90.e671f468a0.Structural
