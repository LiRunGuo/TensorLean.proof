import Reconstruct.Numerics.GemmReplay
import DeepGEMM.sm90_fp8_paged_mqa_logits.sm90_0fe5864333.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `sm90_fp8_paged_mqa_logits` (sm90, `0fe5864333`).

All floating-point / TensorCore GEMM magnitude-scaled bounds & tolerance inequalities
are verified strictly inside Lean's kernel via balanced `CheckTree` chunks (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.Numerics.Gemm
open DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Numerics

namespace DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Numerics

private abbrev seC := @ShiftExact.const
private abbrev seU := @ShiftExact.unknown
private abbrev seV := @ShiftExact.var
private abbrev se1 := @ShiftExact.app1
private abbrev se2 := @ShiftExact.app2
private abbrev se3 := @ShiftExact.app3

private def d_0 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))⟩
private def d_1 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0))⟩
private def d_2 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.negSucc 6) (Int.ofNat 6)), (Dy.mk (Int.ofNat 7) (Int.ofNat 6))⟩
private def d_3 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.negSucc 2) (Int.ofNat 1)), (Dy.mk (Int.ofNat 3) (Int.ofNat 1))⟩
private def d_4 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 3140828656055329) (Int.negSucc 42)), (Dy.mk (Int.negSucc 20) (Int.ofNat 12)), (Dy.mk (Int.ofNat 21) (Int.ofNat 12))⟩
private def d_5 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 786805325630435) (Int.negSucc 38)), (Dy.mk (Int.negSucc 20) (Int.ofNat 13)), (Dy.mk (Int.ofNat 21) (Int.ofNat 13))⟩
private def d_6 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 886982515671683) (Int.negSucc 37)), (Dy.mk (Int.negSucc 62) (Int.ofNat 12)), (Dy.mk (Int.ofNat 63) (Int.ofNat 12))⟩
private def d_7 : DyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 3160248919657201) (Int.negSucc 38)), (Dy.mk (Int.negSucc 20) (Int.ofNat 14)), (Dy.mk (Int.ofNat 21) (Int.ofNat 14))⟩
private def d_8 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 790062277005679) (Int.negSucc 36)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 21) (Int.ofNat 14))⟩
private def d_9 : DyEst := ⟨(Dy.mk (Int.ofNat 33554433) (Int.negSucc 47)), (Dy.mk (Int.ofNat 1185093486145591) (Int.negSucc 34)), (Dy.mk (Int.negSucc 62) (Int.ofNat 15)), (Dy.mk (Int.ofNat 63) (Int.ofNat 15))⟩
private def d_10 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 1185099863252281) (Int.negSucc 33)), (Dy.mk (Int.negSucc 62) (Int.ofNat 16)), (Dy.mk (Int.ofNat 63) (Int.ofNat 16))⟩
private def d_11 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 1777653018750559) (Int.negSucc 33)), (Dy.mk (Int.negSucc 188) (Int.ofNat 15)), (Dy.mk (Int.ofNat 189) (Int.ofNat 15))⟩
private def d_12 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 2370208323497099) (Int.negSucc 33)), (Dy.mk (Int.negSucc 62) (Int.ofNat 17)), (Dy.mk (Int.ofNat 63) (Int.ofNat 17))⟩
private def d_13 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 1481382888746015) (Int.negSucc 32)), (Dy.mk (Int.negSucc 314) (Int.ofNat 15)), (Dy.mk (Int.ofNat 315) (Int.ofNat 15))⟩
private def d_14 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 3555325380735479) (Int.negSucc 33)), (Dy.mk (Int.negSucc 188) (Int.ofNat 16)), (Dy.mk (Int.ofNat 189) (Int.ofNat 16))⟩
private def d_15 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 4147887133227575) (Int.negSucc 33)), (Dy.mk (Int.negSucc 440) (Int.ofNat 15)), (Dy.mk (Int.ofNat 441) (Int.ofNat 15))⟩
private def d_16 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 2370225517484223) (Int.negSucc 32)), (Dy.mk (Int.negSucc 62) (Int.ofNat 18)), (Dy.mk (Int.ofNat 63) (Int.ofNat 18))⟩
private def d_17 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 1185117057239021) (Int.negSucc 30)), (Dy.mk (Int.negSucc 62) (Int.ofNat 19)), (Dy.mk (Int.ofNat 63) (Int.ofNat 19))⟩
private def d_18 : DyEst := ⟨(Dy.mk (Int.ofNat 33554433) (Int.negSucc 47)), (Dy.mk (Int.ofNat 4063258724151437) (Int.negSucc 38)), (Dy.mk (Int.negSucc 3799912185593856) (Int.negSucc 32)), (Dy.mk (Int.ofNat 3799912185593857) (Int.negSucc 32))⟩
private def d_19 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 2031643978686185) (Int.negSucc 36)), (Dy.mk (Int.negSucc 3799912185593856) (Int.negSucc 31)), (Dy.mk (Int.ofNat 3799912185593857) (Int.negSucc 31))⟩
private def d_20 : DyEst := ⟨(Dy.mk (Int.ofNat 1) (Int.negSucc 23)), (Dy.mk (Int.ofNat 2031651347539347) (Int.negSucc 35)), (Dy.mk (Int.negSucc 3799912185593856) (Int.negSucc 30)), (Dy.mk (Int.ofNat 3799912185593857) (Int.negSucc 30))⟩
private def m_0 : MagDyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))⟩
private def m_1 : MagDyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0))⟩
private def m_2 : MagDyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 7) (Int.ofNat 6))⟩
private def m_3 : MagDyEst := ⟨(Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 3) (Int.ofNat 1))⟩
private def m_4 : MagDyEst := ⟨(Dy.mk (Int.ofNat 278561) (Int.negSucc 25)), (Dy.mk (Int.ofNat 4118865265557505) (Int.negSucc 56)), (Dy.mk (Int.ofNat 21) (Int.ofNat 12))⟩
private def m_5 : MagDyEst := ⟨(Dy.mk (Int.ofNat 37465420760129) (Int.negSucc 51)), (Dy.mk (Int.ofNat 4127413728151351) (Int.negSucc 55)), (Dy.mk (Int.ofNat 21) (Int.ofNat 13))⟩
private def m_6 : MagDyEst := ⟨(Dy.mk (Int.ofNat 901037561265609) (Int.negSucc 55)), (Dy.mk (Int.ofNat 3101989384890205) (Int.negSucc 54)), (Dy.mk (Int.ofNat 63) (Int.ofNat 12))⟩
private def m_7 : MagDyEst := ⟨(Dy.mk (Int.ofNat 1203880258422619) (Int.negSucc 55)), (Dy.mk (Int.ofNat 2072290847154263) (Int.negSucc 53)), (Dy.mk (Int.ofNat 21) (Int.ofNat 14))⟩
private def m_8 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407769250293541) (Int.negSucc 56)), (Dy.mk (Int.ofNat 2072290970672423) (Int.negSucc 53)), (Dy.mk (Int.ofNat 21) (Int.ofNat 14))⟩
private def m_9 : MagDyEst := ⟨(Dy.mk (Int.ofNat 601944495935591) (Int.negSucc 54)), (Dy.mk (Int.ofNat 1554218320642943) (Int.negSucc 50)), (Dy.mk (Int.ofNat 63) (Int.ofNat 15))⟩
private def m_10 : MagDyEst := ⟨(Dy.mk (Int.ofNat 601946679297927) (Int.negSucc 54)), (Dy.mk (Int.ofNat 3108436733924517) (Int.negSucc 50)), (Dy.mk (Int.ofNat 63) (Int.ofNat 16))⟩
private def m_11 : MagDyEst := ⟨(Dy.mk (Int.ofNat 601948862660393) (Int.negSucc 54)), (Dy.mk (Int.ofNat 582831904980591) (Int.negSucc 47)), (Dy.mk (Int.ofNat 189) (Int.ofNat 15))⟩
private def m_12 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407804184091957) (Int.negSucc 56)), (Dy.mk (Int.ofNat 1554218459600895) (Int.negSucc 48)), (Dy.mk (Int.ofNat 63) (Int.ofNat 17))⟩
private def m_13 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407812917542863) (Int.negSucc 56)), (Dy.mk (Int.ofNat 971386566200135) (Int.negSucc 47)), (Dy.mk (Int.ofNat 315) (Int.ofNat 15))⟩
private def m_14 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407821650994289) (Int.negSucc 56)), (Dy.mk (Int.ofNat 2331327828359309) (Int.negSucc 48)), (Dy.mk (Int.ofNat 189) (Int.ofNat 16))⟩
private def m_15 : MagDyEst := ⟨(Dy.mk (Int.ofNat 601957596111559) (Int.negSucc 54)), (Dy.mk (Int.ofNat 679970636869503) (Int.negSucc 46)), (Dy.mk (Int.ofNat 441) (Int.ofNat 15))⟩
private def m_16 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407839117898703) (Int.negSucc 56)), (Dy.mk (Int.ofNat 3108437289756381) (Int.negSucc 48)), (Dy.mk (Int.ofNat 63) (Int.ofNat 18))⟩
private def m_17 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407847851351691) (Int.negSucc 56)), (Dy.mk (Int.ofNat 1554218737516841) (Int.negSucc 46)), (Dy.mk (Int.ofNat 63) (Int.ofNat 19))⟩
private def m_18 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407856584805199) (Int.negSucc 56)), (Dy.mk (Int.ofNat 166523446088089) (Int.negSucc 49)), (Dy.mk (Int.ofNat 3799912185593857) (Int.negSucc 32))⟩
private def m_19 : MagDyEst := ⟨(Dy.mk (Int.ofNat 601966329564807) (Int.negSucc 54)), (Dy.mk (Int.ofNat 1332187648109279) (Int.negSucc 51)), (Dy.mk (Int.ofNat 3799912185593857) (Int.negSucc 31))⟩
private def m_20 : MagDyEst := ⟨(Dy.mk (Int.ofNat 2407874051713777) (Int.negSucc 56)), (Dy.mk (Int.ofNat 1332187727513851) (Int.negSucc 50)), (Dy.mk (Int.ofNat 3799912185593857) (Int.negSucc 30))⟩

private theorem rd_mem_0 : rd_0 ∈ summary.readDefs := mem_of_idxFast 0 rfl
private theorem rd_mem_1 : rd_1 ∈ summary.readDefs := mem_of_idxFast 1 rfl
private theorem rd_mem_2 : rd_2 ∈ summary.readDefs := mem_of_idxFast 2 rfl
private theorem rd_mem_3 : rd_3 ∈ summary.readDefs := mem_of_idxFast 3 rfl
private theorem rd_mem_4 : rd_4 ∈ summary.readDefs := mem_of_idxFast 4 rfl
private theorem rd_mem_5 : rd_5 ∈ summary.readDefs := mem_of_idxFast 5 rfl
private theorem rd_mem_6 : rd_6 ∈ summary.readDefs := mem_of_idxFast 6 rfl
private theorem rd_mem_7 : rd_7 ∈ summary.readDefs := mem_of_idxFast 7 rfl
private theorem fd_mem_0 : fd_0 ∈ summary.familyDefs := mem_of_idxFast 0 rfl
private theorem fd_mem_1 : fd_1 ∈ summary.familyDefs := mem_of_idxFast 1 rfl
private theorem fd_mem_2 : fd_2 ∈ summary.familyDefs := mem_of_idxFast 2 rfl
private theorem fd_mem_3 : fd_3 ∈ summary.familyDefs := mem_of_idxFast 3 rfl
private theorem fd_mem_4 : fd_4 ∈ summary.familyDefs := mem_of_idxFast 4 rfl
private theorem fd_mem_5 : fd_5 ∈ summary.familyDefs := mem_of_idxFast 5 rfl
private theorem fd_mem_6 : fd_6 ∈ summary.familyDefs := mem_of_idxFast 6 rfl
private theorem fd_mem_7 : fd_7 ∈ summary.familyDefs := mem_of_idxFast 7 rfl
private theorem fd_mem_8 : fd_8 ∈ summary.familyDefs := mem_of_idxFast 8 rfl
private theorem fd_mem_9 : fd_9 ∈ summary.familyDefs := mem_of_idxFast 9 rfl
private theorem fd_mem_10 : fd_10 ∈ summary.familyDefs := mem_of_idxFast 10 rfl
private theorem fd_mem_11 : fd_11 ∈ summary.familyDefs := mem_of_idxFast 11 rfl
private theorem fd_mem_12 : fd_12 ∈ summary.familyDefs := mem_of_idxFast 12 rfl
private theorem fd_mem_13 : fd_13 ∈ summary.familyDefs := mem_of_idxFast 13 rfl
private theorem fd_mem_14 : fd_14 ∈ summary.familyDefs := mem_of_idxFast 14 rfl
private theorem fd_mem_15 : fd_15 ∈ summary.familyDefs := mem_of_idxFast 15 rfl
private theorem wg_mem_0 : wg_0 ∈ summary.wgDefs := mem_of_idxFast 0 rfl
private theorem wg_mem_1 : wg_1 ∈ summary.wgDefs := mem_of_idxFast 1 rfl
private theorem wg_mem_2 : wg_2 ∈ summary.wgDefs := mem_of_idxFast 2 rfl
private theorem wg_mem_3 : wg_3 ∈ summary.wgDefs := mem_of_idxFast 3 rfl
private theorem wg_mem_4 : wg_4 ∈ summary.wgDefs := mem_of_idxFast 4 rfl
private theorem wg_mem_5 : wg_5 ∈ summary.wgDefs := mem_of_idxFast 5 rfl
private theorem wg_mem_6 : wg_6 ∈ summary.wgDefs := mem_of_idxFast 6 rfl
private theorem wg_mem_7 : wg_7 ∈ summary.wgDefs := mem_of_idxFast 7 rfl
private theorem wg_mem_8 : wg_8 ∈ summary.wgDefs := mem_of_idxFast 8 rfl
private theorem wg_mem_9 : wg_9 ∈ summary.wgDefs := mem_of_idxFast 9 rfl
private theorem wg_mem_10 : wg_10 ∈ summary.wgDefs := mem_of_idxFast 10 rfl
private theorem wg_mem_11 : wg_11 ∈ summary.wgDefs := mem_of_idxFast 11 rfl
private theorem wg_mem_12 : wg_12 ∈ summary.wgDefs := mem_of_idxFast 12 rfl
private theorem wg_mem_13 : wg_13 ∈ summary.wgDefs := mem_of_idxFast 13 rfl
private theorem wg_mem_14 : wg_14 ∈ summary.wgDefs := mem_of_idxFast 14 rfl
private theorem wg_mem_15 : wg_15 ∈ summary.wgDefs := mem_of_idxFast 15 rfl
private theorem wg_mem_16 : wg_16 ∈ summary.wgDefs := mem_of_idxFast 16 rfl
private theorem wg_mem_17 : wg_17 ∈ summary.wgDefs := mem_of_idxFast 17 rfl
private theorem wg_mem_18 : wg_18 ∈ summary.wgDefs := mem_of_idxFast 18 rfl
private theorem wg_mem_19 : wg_19 ∈ summary.wgDefs := mem_of_idxFast 19 rfl
private theorem wg_mem_20 : wg_20 ∈ summary.wgDefs := mem_of_idxFast 20 rfl
private theorem wg_mem_21 : wg_21 ∈ summary.wgDefs := mem_of_idxFast 21 rfl
private theorem wg_mem_22 : wg_22 ∈ summary.wgDefs := mem_of_idxFast 22 rfl
private theorem wg_mem_23 : wg_23 ∈ summary.wgDefs := mem_of_idxFast 23 rfl
private theorem wg_mem_24 : wg_24 ∈ summary.wgDefs := mem_of_idxFast 24 rfl
private theorem wg_mem_25 : wg_25 ∈ summary.wgDefs := mem_of_idxFast 25 rfl
private theorem wg_mem_26 : wg_26 ∈ summary.wgDefs := mem_of_idxFast 26 rfl
private theorem wg_mem_27 : wg_27 ∈ summary.wgDefs := mem_of_idxFast 27 rfl
private theorem wg_mem_28 : wg_28 ∈ summary.wgDefs := mem_of_idxFast 28 rfl
private theorem wg_mem_29 : wg_29 ∈ summary.wgDefs := mem_of_idxFast 29 rfl
private theorem wg_mem_30 : wg_30 ∈ summary.wgDefs := mem_of_idxFast 30 rfl
private theorem wg_mem_31 : wg_31 ∈ summary.wgDefs := mem_of_idxFast 31 rfl

private def chk_0 : CheckTree :=
  CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((!(({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).leRat (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56)))))) (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_0 m_0)) (CheckTree.leaf (checkSelpHull d_0 d_1 d_0)))) (CheckTree.node (CheckTree.leaf (checkMagSelpHull m_0 m_1 m_0)) (CheckTree.node (CheckTree.leaf (isOpaqueTerm (SymTerm.unknown))) (CheckTree.leaf (d_1.rel.nonneg && d_1.abs.nonneg))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (m_1.valid)) (CheckTree.node (CheckTree.leaf ((!(({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).leRat (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 7) (Int.ofNat 6)))))) (CheckTree.leaf (((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 7) (Int.ofNat 6))))))) (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_2 m_2)) (CheckTree.node (CheckTree.leaf ((!(({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).leRat (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 3) (Int.ofNat 1)))))) (CheckTree.leaf (((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 3) (Int.ofNat 1))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_3 m_3)) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_0 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_36) (t_40))) (CheckTree.leaf ((idxListLen (t_243) == some 3))))) (CheckTree.node (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_1 m_2 m_3 m_4 d_4)) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_1 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_43) (t_46))) (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_4 m_2 m_3 m_5 d_5))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_2 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_49) (t_52))) (CheckTree.node (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_5 m_2 m_3 m_6 d_6)) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_3 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_55) (t_58))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_6 m_2 m_3 m_7 d_7)) (CheckTree.leaf (checkFbinArith .fp32 (FBin.max) true false d_7 d_1 d_8))) (CheckTree.node (CheckTree.leaf (checkMagFbin .fp32 (FBin.max) true m_7 m_1 m_8)) (CheckTree.leaf (checkSelpHull d_3 d_1 d_3))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagSelpHull m_3 m_1 m_3)) (CheckTree.node (CheckTree.leaf ((idxListLen (t_255) == some 3))) (CheckTree.leaf ((idxListLen (t_263) == some 3))))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_271) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_279) == some 3))) (CheckTree.leaf ((idxListLen (t_287) == some 3)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_295) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_303) == some 3))) (CheckTree.leaf (checkFbinArith .fp32 (FBin.mul) true false d_8 d_3 d_9)))) (CheckTree.node (CheckTree.leaf (checkMagFbin .fp32 (FBin.mul) true m_8 m_3 m_9)) (CheckTree.node (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_9 d_10)) (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_9 m_10)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_10 d_11)) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_10 m_11)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_11 d_12)))) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_11 m_12)) (CheckTree.node (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_12 d_13)) (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_12 m_13))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_13 d_14)) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_13 m_14)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_14 d_15)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_14 m_15)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_15 d_16))) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_15 m_16)) (CheckTree.leaf ((idxListLen (t_317) == some 3))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_323) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_329) == some 3))) (CheckTree.leaf ((idxListLen (t_335) == some 3))))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_341) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_347) == some 3))) (CheckTree.leaf ((idxListLen (t_353) == some 3)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_359) == some 3))) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.add) true false d_16 d_16 d_17)) (CheckTree.leaf (checkMagFbin .fp32 (FBin.add) true m_16 m_16 m_17)))) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.mul) true false d_0 d_17 d_18)) (CheckTree.node (CheckTree.leaf (checkMagFbin .fp32 (FBin.mul) true m_0 m_17 m_18)) (CheckTree.leaf (((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_4 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_60) (t_62))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_5 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_64) (t_66))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_6 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_68) (t_70))))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_7 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_72) (t_74))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_8 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_76) (t_78))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_9 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_80) (t_82)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_10 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_84) (t_86))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_11 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_88) (t_90))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_12 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_92) (t_94))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_13 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_96) (t_98))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_14 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_100) (t_102)))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_15 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_104) (t_106))) (CheckTree.leaf (checkSelpHull d_18 d_18 d_18))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagSelpHull m_18 m_18 m_18)) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.add) true false d_18 d_18 d_19)) (CheckTree.leaf (checkMagFbin .fp32 (FBin.add) true m_18 m_18 m_19)))) (CheckTree.node (CheckTree.leaf (checkSelpHull d_19 d_19 d_19)) (CheckTree.node (CheckTree.leaf (checkMagSelpHull m_19 m_19 m_19)) (CheckTree.leaf (checkFbinArith .fp32 (FBin.add) true false d_19 d_19 d_20))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagFbin .fp32 (FBin.add) true m_19 m_19 m_20)) (CheckTree.node (CheckTree.leaf (WriteDyEst.Fits ((WriteDyEst.one .fp32 d_20 (some m_20))) (some (.scaled ({ num := (Int.ofNat 1), den := 50, den_nz := by decide, reduced := by decide } : ℚ) ({ num := (Int.ofNat 3), den := 5, den_nz := by decide, reduced := by decide } : ℚ))))) (CheckTree.leaf ((idxListLen (t_1575) == some 3))))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_1586) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_1593) == some 3))) (CheckTree.leaf ((idxListLen (t_1600) == some 3))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_1607) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_1614) == some 3))) (CheckTree.leaf ((idxListLen (t_1621) == some 3))))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_1628) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_1642) == some 3))) (CheckTree.leaf ((idxListLen (t_1648) == some 3)))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_1654) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_1660) == some 3))) (CheckTree.leaf ((idxListLen (t_1666) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_1672) == some 3))) (CheckTree.leaf ((idxListLen (t_1678) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_1684) == some 3))) (CheckTree.leaf (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk_0_ok : chk_0.allTrue = true := by decide
private theorem cG_0 (n : Nat) : chk_0.get n = true := CheckTree.get_of_allTrue chk_0_ok n

private theorem ck_0 : ((!(({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).leRat (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))))) = true := cG_0 0
private theorem ck_1 : (checkMagOfDyEst d_0 m_0) = true := cG_0 32
private theorem ck_2 : (checkSelpHull d_0 d_1 d_0) = true := cG_0 96
private theorem ck_3 : (checkMagSelpHull m_0 m_1 m_0) = true := cG_0 16
private theorem ck_4 : (isOpaqueTerm (SymTerm.unknown)) = true := cG_0 48
private theorem ck_5 : (d_1.rel.nonneg && d_1.abs.nonneg) = true := cG_0 112
private theorem ck_6 : (m_1.valid) = true := cG_0 8
private theorem ck_7 : ((!(({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).leRat (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 7) (Int.ofNat 6))))) = true := cG_0 40
private theorem ck_8 : (((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 7) (Int.ofNat 6)))) = true := cG_0 104
private theorem ck_9 : (checkMagOfDyEst d_2 m_2) = true := cG_0 24
private theorem ck_16 : ((!(({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).leRat (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 3) (Int.ofNat 1))))) = true := cG_0 56
private theorem ck_17 : (((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 3) (Int.ofNat 1)))) = true := cG_0 120
private theorem ck_18 : (checkMagOfDyEst d_3 m_3) = true := cG_0 4
private theorem ck_21 : (checkReduceMsumDotFp8 summary fd_0 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_36) (t_40)) = true := cG_0 36
private theorem ck_24 : ((idxListLen (t_243) == some 3)) = true := cG_0 100
private theorem ck_25 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_1 m_2 m_3 m_4 d_4) = true := cG_0 20
private theorem ck_30 : (checkReduceMsumDotFp8 summary fd_1 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_43) (t_46)) = true := cG_0 52
private theorem ck_31 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_4 m_2 m_3 m_5 d_5) = true := cG_0 116
private theorem ck_36 : (checkReduceMsumDotFp8 summary fd_2 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_49) (t_52)) = true := cG_0 12
private theorem ck_37 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_5 m_2 m_3 m_6 d_6) = true := cG_0 44
private theorem ck_42 : (checkReduceMsumDotFp8 summary fd_3 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_55) (t_58)) = true := cG_0 108
private theorem ck_43 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_6 m_2 m_3 m_7 d_7) = true := cG_0 28
private theorem ck_44 : (checkFbinArith .fp32 (FBin.max) true false d_7 d_1 d_8) = true := cG_0 92
private theorem ck_45 : (checkMagFbin .fp32 (FBin.max) true m_7 m_1 m_8) = true := cG_0 60
private theorem ck_46 : (checkSelpHull d_3 d_1 d_3) = true := cG_0 124
private theorem ck_47 : (checkMagSelpHull m_3 m_1 m_3) = true := cG_0 2
private theorem ck_50 : ((idxListLen (t_255) == some 3)) = true := cG_0 34
private theorem ck_53 : ((idxListLen (t_263) == some 3)) = true := cG_0 98
private theorem ck_56 : ((idxListLen (t_271) == some 3)) = true := cG_0 18
private theorem ck_59 : ((idxListLen (t_279) == some 3)) = true := cG_0 50
private theorem ck_62 : ((idxListLen (t_287) == some 3)) = true := cG_0 114
private theorem ck_65 : ((idxListLen (t_295) == some 3)) = true := cG_0 10
private theorem ck_68 : ((idxListLen (t_303) == some 3)) = true := cG_0 42
private theorem ck_69 : (checkFbinArith .fp32 (FBin.mul) true false d_8 d_3 d_9) = true := cG_0 106
private theorem ck_70 : (checkMagFbin .fp32 (FBin.mul) true m_8 m_3 m_9) = true := cG_0 26
private theorem ck_71 : (checkFfma .fp32 true false d_8 d_3 d_9 d_10) = true := cG_0 58
private theorem ck_72 : (checkMagFfma .fp32 true m_8 m_3 m_9 m_10) = true := cG_0 122
private theorem ck_73 : (checkFfma .fp32 true false d_8 d_3 d_10 d_11) = true := cG_0 6
private theorem ck_74 : (checkMagFfma .fp32 true m_8 m_3 m_10 m_11) = true := cG_0 38
private theorem ck_75 : (checkFfma .fp32 true false d_8 d_3 d_11 d_12) = true := cG_0 102
private theorem ck_76 : (checkMagFfma .fp32 true m_8 m_3 m_11 m_12) = true := cG_0 22
private theorem ck_77 : (checkFfma .fp32 true false d_8 d_3 d_12 d_13) = true := cG_0 54
private theorem ck_78 : (checkMagFfma .fp32 true m_8 m_3 m_12 m_13) = true := cG_0 118
private theorem ck_79 : (checkFfma .fp32 true false d_8 d_3 d_13 d_14) = true := cG_0 14
private theorem ck_80 : (checkMagFfma .fp32 true m_8 m_3 m_13 m_14) = true := cG_0 46
private theorem ck_81 : (checkFfma .fp32 true false d_8 d_3 d_14 d_15) = true := cG_0 110
private theorem ck_82 : (checkMagFfma .fp32 true m_8 m_3 m_14 m_15) = true := cG_0 30
private theorem ck_83 : (checkFfma .fp32 true false d_8 d_3 d_15 d_16) = true := cG_0 94
private theorem ck_84 : (checkMagFfma .fp32 true m_8 m_3 m_15 m_16) = true := cG_0 62
private theorem ck_87 : ((idxListLen (t_317) == some 3)) = true := cG_0 126
private theorem ck_90 : ((idxListLen (t_323) == some 3)) = true := cG_0 1
private theorem ck_93 : ((idxListLen (t_329) == some 3)) = true := cG_0 33
private theorem ck_96 : ((idxListLen (t_335) == some 3)) = true := cG_0 97
private theorem ck_99 : ((idxListLen (t_341) == some 3)) = true := cG_0 17
private theorem ck_102 : ((idxListLen (t_347) == some 3)) = true := cG_0 49
private theorem ck_105 : ((idxListLen (t_353) == some 3)) = true := cG_0 113
private theorem ck_108 : ((idxListLen (t_359) == some 3)) = true := cG_0 9
private theorem ck_109 : (checkFbinArith .fp32 (FBin.add) true false d_16 d_16 d_17) = true := cG_0 41
private theorem ck_110 : (checkMagFbin .fp32 (FBin.add) true m_16 m_16 m_17) = true := cG_0 105
private theorem ck_111 : (checkFbinArith .fp32 (FBin.mul) true false d_0 d_17 d_18) = true := cG_0 25
private theorem ck_112 : (checkMagFbin .fp32 (FBin.mul) true m_0 m_17 m_18) = true := cG_0 57
private theorem ck_113 : (((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56)))) = true := cG_0 121
private theorem ck_118 : (checkReduceMsumDotFp8 summary fd_4 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_60) (t_62)) = true := cG_0 5
private theorem ck_119 : (checkReduceMsumDotFp8 summary fd_5 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_64) (t_66)) = true := cG_0 37
private theorem ck_120 : (checkReduceMsumDotFp8 summary fd_6 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_68) (t_70)) = true := cG_0 101
private theorem ck_121 : (checkReduceMsumDotFp8 summary fd_7 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_72) (t_74)) = true := cG_0 21
private theorem ck_122 : (checkReduceMsumDotFp8 summary fd_8 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_76) (t_78)) = true := cG_0 53
private theorem ck_123 : (checkReduceMsumDotFp8 summary fd_9 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_80) (t_82)) = true := cG_0 117
private theorem ck_124 : (checkReduceMsumDotFp8 summary fd_10 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_84) (t_86)) = true := cG_0 13
private theorem ck_125 : (checkReduceMsumDotFp8 summary fd_11 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_88) (t_90)) = true := cG_0 45
private theorem ck_126 : (checkReduceMsumDotFp8 summary fd_12 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_92) (t_94)) = true := cG_0 109
private theorem ck_127 : (checkReduceMsumDotFp8 summary fd_13 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_96) (t_98)) = true := cG_0 29
private theorem ck_128 : (checkReduceMsumDotFp8 summary fd_14 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_100) (t_102)) = true := cG_0 93
private theorem ck_129 : (checkReduceMsumDotFp8 summary fd_15 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_104) (t_106)) = true := cG_0 61
private theorem ck_130 : (checkSelpHull d_18 d_18 d_18) = true := cG_0 125
private theorem ck_131 : (checkMagSelpHull m_18 m_18 m_18) = true := cG_0 3
private theorem ck_132 : (checkFbinArith .fp32 (FBin.add) true false d_18 d_18 d_19) = true := cG_0 35
private theorem ck_133 : (checkMagFbin .fp32 (FBin.add) true m_18 m_18 m_19) = true := cG_0 99
private theorem ck_138 : (checkSelpHull d_19 d_19 d_19) = true := cG_0 19
private theorem ck_139 : (checkMagSelpHull m_19 m_19 m_19) = true := cG_0 51
private theorem ck_140 : (checkFbinArith .fp32 (FBin.add) true false d_19 d_19 d_20) = true := cG_0 115
private theorem ck_141 : (checkMagFbin .fp32 (FBin.add) true m_19 m_19 m_20) = true := cG_0 11
private theorem ck_142 : (WriteDyEst.Fits ((WriteDyEst.one .fp32 d_20 (some m_20))) (some (.scaled ({ num := (Int.ofNat 1), den := 50, den_nz := by decide, reduced := by decide } : ℚ) ({ num := (Int.ofNat 3), den := 5, den_nz := by decide, reduced := by decide } : ℚ)))) = true := cG_0 43
private theorem ck_145 : ((idxListLen (t_1575) == some 3)) = true := cG_0 107
private theorem ck_148 : ((idxListLen (t_1586) == some 3)) = true := cG_0 27
private theorem ck_151 : ((idxListLen (t_1593) == some 3)) = true := cG_0 59
private theorem ck_154 : ((idxListLen (t_1600) == some 3)) = true := cG_0 123
private theorem ck_157 : ((idxListLen (t_1607) == some 3)) = true := cG_0 7
private theorem ck_160 : ((idxListLen (t_1614) == some 3)) = true := cG_0 39
private theorem ck_163 : ((idxListLen (t_1621) == some 3)) = true := cG_0 103
private theorem ck_166 : ((idxListLen (t_1628) == some 3)) = true := cG_0 23
private theorem ck_169 : ((idxListLen (t_1642) == some 3)) = true := cG_0 55
private theorem ck_172 : ((idxListLen (t_1648) == some 3)) = true := cG_0 119
private theorem ck_175 : ((idxListLen (t_1654) == some 3)) = true := cG_0 15
private theorem ck_178 : ((idxListLen (t_1660) == some 3)) = true := cG_0 47
private theorem ck_181 : ((idxListLen (t_1666) == some 3)) = true := cG_0 111
private theorem ck_184 : ((idxListLen (t_1672) == some 3)) = true := cG_0 31
private theorem ck_187 : ((idxListLen (t_1678) == some 3)) = true := cG_0 95
private theorem ck_190 : ((idxListLen (t_1684) == some 3)) = true := cG_0 63
private theorem ck_191 : (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV) = true := cG_0 127

private theorem exactDag_se (i : Nat) : ShiftExact (dagTerm exactDag i) := decodeExactDag_shiftExact (f1s := exactF1) (f2s := exactF2) (f3s := exactF3) (vs := exactV) ck_191 i

private theorem se_5 : ShiftExact (t_1) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_59 : ShiftExact (t_9) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_104 : ShiftExact (t_17) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_149 : ShiftExact (t_25) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_196 : ShiftExact (t_5) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_206 : ShiftExact (t_13) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_211 : ShiftExact (t_21) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_216 : ShiftExact (t_29) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_258 : ShiftExact (t_33) := (se2 rfl (se2 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)) (seC _)))
private theorem se_265 : ShiftExact (t_34) := (se2 rfl (se2 rfl (se2 rfl se_258 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_268 : ShiftExact (t_37) := (se2 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)) (seC _))
private theorem se_275 : ShiftExact (t_38) := (se2 rfl (se2 rfl (se2 rfl se_268 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_279 : ShiftExact (t_242) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_285 : ShiftExact (t_41) := (se2 rfl (se2 rfl (se2 rfl se_258 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_292 : ShiftExact (t_44) := (se2 rfl (se2 rfl (se2 rfl se_268 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_297 : ShiftExact (t_47) := (se2 rfl (se2 rfl (se2 rfl se_258 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_304 : ShiftExact (t_50) := (se2 rfl (se2 rfl (se2 rfl se_268 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_309 : ShiftExact (t_53) := (se2 rfl (se2 rfl (se2 rfl se_258 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_316 : ShiftExact (t_56) := (se2 rfl (se2 rfl (se2 rfl se_268 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_319 : ShiftExact (t_254) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_323 : ShiftExact (t_262) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_326 : ShiftExact (t_270) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_330 : ShiftExact (t_278) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_333 : ShiftExact (t_286) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_336 : ShiftExact (t_294) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_340 : ShiftExact (t_302) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_351 : ShiftExact (t_376) := (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _))
private theorem se_355 : ShiftExact (t_377) := (se2 rfl se_351 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)))
private theorem se_358 : ShiftExact (t_777) := (se2 rfl se_351 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)))
private theorem se_363 : ShiftExact (t_876) := (se2 rfl (se2 rfl (se2 rfl se_358 (seC _)) (seC _)) (se2 rfl (se2 rfl se_358 (seC _)) (seC _)))
private theorem se_364 : ShiftExact (t_1574) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_366 : ShiftExact (t_1585) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_368 : ShiftExact (t_1592) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_370 : ShiftExact (t_1599) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_372 : ShiftExact (t_1606) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_374 : ShiftExact (t_1613) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_376 : ShiftExact (t_1620) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_378 : ShiftExact (t_1627) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))

private theorem wg_gemm_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn wg_0.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn wg_0.body := by
  have hreads : summary.ReadsWithinList wg_0.reads (envAtElem envHw0 wg_0.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_0 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_0.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_0.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_0.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_0.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) := hsh0.envAtElem wg_0.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (t_108) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (t_109) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (t_110) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn wg_1.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn wg_1.body := by
  have hreads : summary.ReadsWithinList wg_1.reads (envAtElem envHw0 wg_1.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_1 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_1.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_1.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_1.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_1.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) := hsh0.envAtElem wg_1.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (t_112) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (t_113) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (t_114) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_0.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_36) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_36) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := hsh0.envAtIndices fd_0.depth tv kv fd_0.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_35) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_35) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_0 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_265).1 (se_265).2 (wg_gemm_0_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_36) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_36) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_0.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_40) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_40) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_0.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) := hsh0.envAtIndices fd_0.depth tv kv fd_0.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_39) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_39) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_1 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_275).1 (se_275).2 (wg_gemm_1_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_40) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .fp32 (t_40) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_2_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn wg_2.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn wg_2.body := by
  have hreads : summary.ReadsWithinList wg_2.reads (envAtElem envHw0 wg_2.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_2 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_2.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_2.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_2.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_2.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) := hsh0.envAtElem wg_2.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (t_116) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (t_117) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (t_118) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_3_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn wg_3.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn wg_3.body := by
  have hreads : summary.ReadsWithinList wg_3.reads (envAtElem envHw0 wg_3.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_3 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_3.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_3.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_3.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_3.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) := hsh0.envAtElem wg_3.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (t_120) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (t_121) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (t_122) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_1.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_43) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_43) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := hsh0.envAtIndices fd_1.depth tv kv fd_1.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_42) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_42) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_2 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_285).1 (se_285).2 (wg_gemm_2_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_43) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_43) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_1.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_46) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_46) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_1.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) := hsh0.envAtIndices fd_1.depth tv kv fd_1.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_45) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_45) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_3 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_292).1 (se_292).2 (wg_gemm_3_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_46) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .fp32 (t_46) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_4_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn wg_4.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn wg_4.body := by
  have hreads : summary.ReadsWithinList wg_4.reads (envAtElem envHw0 wg_4.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_4 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_4.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_4.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_4.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_4.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) := hsh0.envAtElem wg_4.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (t_124) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (t_125) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (t_126) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_5_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn wg_5.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn wg_5.body := by
  have hreads : summary.ReadsWithinList wg_5.reads (envAtElem envHw0 wg_5.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_5 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_5.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_5.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_5.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_5.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) := hsh0.envAtElem wg_5.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (t_128) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (t_129) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (t_130) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_2_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_2.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_49) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_49) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_2.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_2.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) := hsh0.envAtIndices fd_2.depth tv kv fd_2.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_48) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_48) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_4 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_297).1 (se_297).2 (wg_gemm_4_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_49) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_49) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_2_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_2.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_52) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_52) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_2.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_2.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) := hsh0.envAtIndices fd_2.depth tv kv fd_2.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_51) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_51) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_5 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_304).1 (se_304).2 (wg_gemm_5_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_52) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .fp32 (t_52) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_6_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn wg_6.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn wg_6.body := by
  have hreads : summary.ReadsWithinList wg_6.reads (envAtElem envHw0 wg_6.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_6 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_6.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_6.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_6.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_6.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) := hsh0.envAtElem wg_6.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (t_132) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (t_133) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (t_134) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_7_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn wg_7.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn wg_7.body := by
  have hreads : summary.ReadsWithinList wg_7.reads (envAtElem envHw0 wg_7.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_7 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_7.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_7.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_7.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_7.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) := hsh0.envAtElem wg_7.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (t_136) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (t_137) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (t_138) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_3_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_3.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_55) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_55) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_3.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_3.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) := hsh0.envAtIndices fd_3.depth tv kv fd_3.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_54) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_54) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_6 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_309).1 (se_309).2 (wg_gemm_6_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_55) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_55) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_3_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_3.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_58) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_58) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_3.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_3.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) := hsh0.envAtIndices fd_3.depth tv kv fd_3.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_57) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_57) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_7 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_316).1 (se_316).2 (wg_gemm_7_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_58) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_58) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem rd_gemm_0_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 .fp32 rd_0.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 .fp32 rd_0.body := by
  have hreads : summary.ReadsWithinList rd_0.reads (envAt envHw0 rd_0.depth tv kv) M0 := hdreads.1 _ rd_mem_0 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_0.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_0.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_0.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_0.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) := hsh0.envAt rd_0.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 .fp32 (t_1) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_5 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 .fp32 (t_2) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_0.depth tv kv) (envAt envHw0 rd_0.depth tv kv) M0 .fp32 (t_3) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem rd_gemm_2_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 rd_2.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 rd_2.body := by
  have hreads : summary.ReadsWithinList rd_2.reads (envAt envHw0 rd_2.depth tv kv) M0 := hdreads.1 _ rd_mem_2 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_2.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_2.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_2.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_2.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) := hsh0.envAt rd_2.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 (t_9) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_59 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 (t_10) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 (t_11) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem wg_gemm_8_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn wg_8.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn wg_8.body := by
  have hreads : summary.ReadsWithinList wg_8.reads (envAtElem envHw0 wg_8.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_8 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_8.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_8.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_8.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_8.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) := hsh0.envAtElem wg_8.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (t_140) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (t_141) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (t_142) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_9_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn wg_9.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn wg_9.body := by
  have hreads : summary.ReadsWithinList wg_9.reads (envAtElem envHw0 wg_9.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_9 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_9.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_9.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_9.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_9.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) := hsh0.envAtElem wg_9.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (t_144) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (t_145) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (t_146) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_4_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_4.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_60) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_60) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_4.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_4.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) := hsh0.envAtIndices fd_4.depth tv kv fd_4.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .e4m3fn (t_59) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .e4m3fn (t_59) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_8 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_265).1 (se_265).2 (wg_gemm_8_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_60) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_60) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_4_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_4.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_62) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_62) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_4.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_4.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) := hsh0.envAtIndices fd_4.depth tv kv fd_4.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .e4m3fn (t_61) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .e4m3fn (t_61) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_9 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_275).1 (se_275).2 (wg_gemm_9_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_62) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) v) M0 .fp32 (t_62) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_10_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn wg_10.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn wg_10.body := by
  have hreads : summary.ReadsWithinList wg_10.reads (envAtElem envHw0 wg_10.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_10 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_10.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_10.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_10.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_10.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) := hsh0.envAtElem wg_10.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (t_148) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (t_149) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (t_150) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_11_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn wg_11.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn wg_11.body := by
  have hreads : summary.ReadsWithinList wg_11.reads (envAtElem envHw0 wg_11.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_11 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_11.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_11.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_11.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_11.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) := hsh0.envAtElem wg_11.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (t_152) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (t_153) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (t_154) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_5_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_5.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_64) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_64) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_5.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_5.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) := hsh0.envAtIndices fd_5.depth tv kv fd_5.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .e4m3fn (t_63) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .e4m3fn (t_63) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_10 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_285).1 (se_285).2 (wg_gemm_10_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_64) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_64) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_5_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_5.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_66) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_66) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_5.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_5.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) := hsh0.envAtIndices fd_5.depth tv kv fd_5.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .e4m3fn (t_65) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .e4m3fn (t_65) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_11 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_292).1 (se_292).2 (wg_gemm_11_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_66) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) v) M0 .fp32 (t_66) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_12_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn wg_12.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn wg_12.body := by
  have hreads : summary.ReadsWithinList wg_12.reads (envAtElem envHw0 wg_12.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_12 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_12.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_12.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_12.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_12.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) := hsh0.envAtElem wg_12.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (t_156) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (t_157) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (t_158) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_13_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn wg_13.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn wg_13.body := by
  have hreads : summary.ReadsWithinList wg_13.reads (envAtElem envHw0 wg_13.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_13 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_13.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_13.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_13.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_13.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) := hsh0.envAtElem wg_13.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (t_160) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (t_161) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (t_162) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_6_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_6.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_68) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_68) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_6.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_6.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) := hsh0.envAtIndices fd_6.depth tv kv fd_6.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .e4m3fn (t_67) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .e4m3fn (t_67) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_12 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_297).1 (se_297).2 (wg_gemm_12_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_68) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_68) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_6_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_6.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_70) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_70) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_6.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_6.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) := hsh0.envAtIndices fd_6.depth tv kv fd_6.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .e4m3fn (t_69) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .e4m3fn (t_69) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_13 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_304).1 (se_304).2 (wg_gemm_13_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_70) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) v) M0 .fp32 (t_70) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_14_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn wg_14.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn wg_14.body := by
  have hreads : summary.ReadsWithinList wg_14.reads (envAtElem envHw0 wg_14.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_14 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_14.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_14.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_14.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_14.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) := hsh0.envAtElem wg_14.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (t_164) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (t_165) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (t_166) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_15_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn wg_15.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn wg_15.body := by
  have hreads : summary.ReadsWithinList wg_15.reads (envAtElem envHw0 wg_15.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_15 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_15.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_15.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_15.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_15.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) := hsh0.envAtElem wg_15.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (t_168) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (t_169) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (t_170) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_7_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_7.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_72) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_72) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_7.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_7.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) := hsh0.envAtIndices fd_7.depth tv kv fd_7.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .e4m3fn (t_71) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .e4m3fn (t_71) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_14 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_309).1 (se_309).2 (wg_gemm_14_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_72) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_72) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_7_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_7.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_74) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_74) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_7.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_7.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) := hsh0.envAtIndices fd_7.depth tv kv fd_7.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .e4m3fn (t_73) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .e4m3fn (t_73) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_15 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_316).1 (se_316).2 (wg_gemm_15_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_74) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) v) M0 .fp32 (t_74) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem rd_gemm_4_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 rd_4.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 rd_4.body := by
  have hreads : summary.ReadsWithinList rd_4.reads (envAt envHw0 rd_4.depth tv kv) M0 := hdreads.1 _ rd_mem_4 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_4.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_4.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_4.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_4.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) := hsh0.envAt rd_4.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 (t_17) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_104 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 (t_18) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 (t_19) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem wg_gemm_16_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn wg_16.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn wg_16.body := by
  have hreads : summary.ReadsWithinList wg_16.reads (envAtElem envHw0 wg_16.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_16 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_16.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_16.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_16.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_16.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) := hsh0.envAtElem wg_16.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (t_172) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (t_173) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (t_174) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_17_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn wg_17.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn wg_17.body := by
  have hreads : summary.ReadsWithinList wg_17.reads (envAtElem envHw0 wg_17.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_17 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_17.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_17.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_17.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_17.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) := hsh0.envAtElem wg_17.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (t_176) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (t_177) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (t_178) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_8_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_8.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_76) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_76) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_8.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_8.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) := hsh0.envAtIndices fd_8.depth tv kv fd_8.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .e4m3fn (t_75) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .e4m3fn (t_75) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_16 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_265).1 (se_265).2 (wg_gemm_16_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_76) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_76) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_8_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_8.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_78) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_78) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_8.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_8.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) := hsh0.envAtIndices fd_8.depth tv kv fd_8.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .e4m3fn (t_77) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .e4m3fn (t_77) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_17 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_275).1 (se_275).2 (wg_gemm_17_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_78) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) v) M0 .fp32 (t_78) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_18_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn wg_18.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn wg_18.body := by
  have hreads : summary.ReadsWithinList wg_18.reads (envAtElem envHw0 wg_18.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_18 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_18.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_18.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_18.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_18.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) := hsh0.envAtElem wg_18.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (t_180) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (t_181) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (t_182) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_19_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn wg_19.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn wg_19.body := by
  have hreads : summary.ReadsWithinList wg_19.reads (envAtElem envHw0 wg_19.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_19 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_19.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_19.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_19.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_19.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) := hsh0.envAtElem wg_19.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (t_184) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (t_185) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (t_186) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_9_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_9.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_80) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_80) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_9.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_9.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) := hsh0.envAtIndices fd_9.depth tv kv fd_9.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .e4m3fn (t_79) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .e4m3fn (t_79) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_18 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_285).1 (se_285).2 (wg_gemm_18_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_80) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_80) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_9_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_9.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_82) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_82) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_9.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_9.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) := hsh0.envAtIndices fd_9.depth tv kv fd_9.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .e4m3fn (t_81) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .e4m3fn (t_81) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_19 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_292).1 (se_292).2 (wg_gemm_19_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_82) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) v) M0 .fp32 (t_82) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_20_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn wg_20.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn wg_20.body := by
  have hreads : summary.ReadsWithinList wg_20.reads (envAtElem envHw0 wg_20.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_20 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_20.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_20.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_20.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_20.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) := hsh0.envAtElem wg_20.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (t_188) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (t_189) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (t_190) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_21_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn wg_21.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn wg_21.body := by
  have hreads : summary.ReadsWithinList wg_21.reads (envAtElem envHw0 wg_21.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_21 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_21.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_21.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_21.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_21.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) := hsh0.envAtElem wg_21.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (t_192) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (t_193) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (t_194) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_10_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_10.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_84) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_84) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_10.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_10.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) := hsh0.envAtIndices fd_10.depth tv kv fd_10.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .e4m3fn (t_83) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .e4m3fn (t_83) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_20 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_297).1 (se_297).2 (wg_gemm_20_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_84) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_84) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_10_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_10.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_86) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_86) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_10.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_10.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) := hsh0.envAtIndices fd_10.depth tv kv fd_10.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .e4m3fn (t_85) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .e4m3fn (t_85) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_21 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_304).1 (se_304).2 (wg_gemm_21_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_86) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) v) M0 .fp32 (t_86) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_22_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn wg_22.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn wg_22.body := by
  have hreads : summary.ReadsWithinList wg_22.reads (envAtElem envHw0 wg_22.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_22 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_22.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_22.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_22.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_22.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) := hsh0.envAtElem wg_22.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (t_196) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (t_197) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (t_198) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_23_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn wg_23.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn wg_23.body := by
  have hreads : summary.ReadsWithinList wg_23.reads (envAtElem envHw0 wg_23.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_23 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_23.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_23.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_23.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_23.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) := hsh0.envAtElem wg_23.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (t_200) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (t_201) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (t_202) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_11_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_11.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_88) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_88) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_11.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_11.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) := hsh0.envAtIndices fd_11.depth tv kv fd_11.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .e4m3fn (t_87) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .e4m3fn (t_87) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_22 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_309).1 (se_309).2 (wg_gemm_22_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_88) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_88) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_11_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_11.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_90) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_90) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_11.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_11.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) := hsh0.envAtIndices fd_11.depth tv kv fd_11.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .e4m3fn (t_89) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .e4m3fn (t_89) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_23 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_316).1 (se_316).2 (wg_gemm_23_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_90) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) v) M0 .fp32 (t_90) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem rd_gemm_6_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 rd_6.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 rd_6.body := by
  have hreads : summary.ReadsWithinList rd_6.reads (envAt envHw0 rd_6.depth tv kv) M0 := hdreads.1 _ rd_mem_6 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_6.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_6.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_6.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_6.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) := hsh0.envAt rd_6.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 (t_25) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_149 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 (t_26) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 (t_27) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem wg_gemm_24_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn wg_24.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn wg_24.body := by
  have hreads : summary.ReadsWithinList wg_24.reads (envAtElem envHw0 wg_24.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_24 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_24.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_24.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_24.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_24.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) := hsh0.envAtElem wg_24.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (t_204) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (t_205) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (t_206) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_25_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn wg_25.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn wg_25.body := by
  have hreads : summary.ReadsWithinList wg_25.reads (envAtElem envHw0 wg_25.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_25 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_25.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_25.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_25.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_25.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) := hsh0.envAtElem wg_25.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (t_208) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (t_209) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (t_210) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_12_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_12.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_92) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_92) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_12.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_12.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) := hsh0.envAtIndices fd_12.depth tv kv fd_12.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .e4m3fn (t_91) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .e4m3fn (t_91) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_24 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_265).1 (se_265).2 (wg_gemm_24_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_92) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_92) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_12_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_12.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_94) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_94) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_12.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_12.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) := hsh0.envAtIndices fd_12.depth tv kv fd_12.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .e4m3fn (t_93) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .e4m3fn (t_93) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_25 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_275).1 (se_275).2 (wg_gemm_25_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_94) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) v) M0 .fp32 (t_94) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_26_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn wg_26.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn wg_26.body := by
  have hreads : summary.ReadsWithinList wg_26.reads (envAtElem envHw0 wg_26.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_26 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_26.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_26.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_26.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_26.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) := hsh0.envAtElem wg_26.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (t_212) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (t_213) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (t_214) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_27_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn wg_27.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn wg_27.body := by
  have hreads : summary.ReadsWithinList wg_27.reads (envAtElem envHw0 wg_27.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_27 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_27.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_27.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_27.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_27.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) := hsh0.envAtElem wg_27.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (t_216) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (t_217) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (t_218) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_13_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_13.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_96) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_96) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_13.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_13.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) := hsh0.envAtIndices fd_13.depth tv kv fd_13.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .e4m3fn (t_95) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .e4m3fn (t_95) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_26 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_285).1 (se_285).2 (wg_gemm_26_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_96) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_96) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_13_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_13.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_98) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_98) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_13.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_13.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) := hsh0.envAtIndices fd_13.depth tv kv fd_13.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .e4m3fn (t_97) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .e4m3fn (t_97) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_27 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_292).1 (se_292).2 (wg_gemm_27_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_98) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) v) M0 .fp32 (t_98) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_28_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn wg_28.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn wg_28.body := by
  have hreads : summary.ReadsWithinList wg_28.reads (envAtElem envHw0 wg_28.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_28 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_28.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_28.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_28.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_28.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) := hsh0.envAtElem wg_28.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (t_220) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (t_221) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (t_222) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_29_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn wg_29.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn wg_29.body := by
  have hreads : summary.ReadsWithinList wg_29.reads (envAtElem envHw0 wg_29.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_29 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_29.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_29.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_29.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_29.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) := hsh0.envAtElem wg_29.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (t_224) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (t_225) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (t_226) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_14_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_14.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_100) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_100) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_14.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_14.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) := hsh0.envAtIndices fd_14.depth tv kv fd_14.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .e4m3fn (t_99) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .e4m3fn (t_99) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_28 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_297).1 (se_297).2 (wg_gemm_28_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_100) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_100) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_14_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_14.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_102) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_102) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_14.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_14.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) := hsh0.envAtIndices fd_14.depth tv kv fd_14.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .e4m3fn (t_101) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .e4m3fn (t_101) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_29 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_304).1 (se_304).2 (wg_gemm_29_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_102) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) v) M0 .fp32 (t_102) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem wg_gemm_30_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn wg_30.body ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn wg_30.body := by
  have hreads : summary.ReadsWithinList wg_30.reads (envAtElem envHw0 wg_30.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_30 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_30.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_30.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_30.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_30.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) := hsh0.envAtElem wg_30.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (t_228) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (t_229) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (t_230) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_9 hsh_4⟩

private theorem wg_gemm_31_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv nv : ℤ) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn wg_31.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn wg_31.body := by
  have hreads : summary.ReadsWithinList wg_31.reads (envAtElem envHw0 wg_31.depth tv kv nv) M0 := hruns.2.2.2.2.1 _ wg_mem_31 tv kv nv
  have hagS : EnvGlobalAgree envS0 (envAtElem envS0 wg_31.depth tv kv nv) := (EnvGlobalAgree.refl envS0).envAtElem wg_31.depth tv kv nv
  have hagH : EnvGlobalAgree envHw0 (envAtElem envHw0 wg_31.depth tv kv nv) := (EnvGlobalAgree.refl envHw0).envAtElem wg_31.depth tv kv nv
  have hsh : EnvShiftAgree (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) := hsh0.envAtElem wg_31.depth tv kv nv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (t_232) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (t_233) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (t_234) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_15_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_15.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_104) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_104) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_15.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_15.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) := hsh0.envAtIndices fd_15.depth tv kv fd_15.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .e4m3fn (t_103) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .e4m3fn (t_103) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_30 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_309).1 (se_309).2 (wg_gemm_30_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_104) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_104) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_15_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_15.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_106) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_106) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_15.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_15.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) := hsh0.envAtIndices fd_15.depth tv kv fd_15.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .e4m3fn (t_105) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .e4m3fn (t_105) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_31 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_316).1 (se_316).2 (wg_gemm_31_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_106) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) v) M0 .fp32 (t_106) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem rd_gemm_1_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 rd_1.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 rd_1.body := by
  have hreads : summary.ReadsWithinList rd_1.reads (envAt envHw0 rd_1.depth tv kv) M0 := hdreads.1 _ rd_mem_1 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_1.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_1.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_1.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_1.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) := hsh0.envAt rd_1.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 (t_5) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_196 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 (t_6) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 (t_7) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem rd_gemm_3_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 rd_3.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 rd_3.body := by
  have hreads : summary.ReadsWithinList rd_3.reads (envAt envHw0 rd_3.depth tv kv) M0 := hdreads.1 _ rd_mem_3 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_3.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_3.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_3.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_3.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) := hsh0.envAt rd_3.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 (t_13) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_206 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 (t_14) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 (t_15) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem rd_gemm_5_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 rd_5.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 rd_5.body := by
  have hreads : summary.ReadsWithinList rd_5.reads (envAt envHw0 rd_5.depth tv kv) M0 := hdreads.1 _ rd_mem_5 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_5.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_5.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_5.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_5.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) := hsh0.envAt rd_5.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 (t_21) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_211 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 (t_22) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 (t_23) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem rd_gemm_7_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) :
    ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 rd_7.body ∧
    ShiftMagHolds summary.shiftSites m_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 rd_7.body := by
  have hreads : summary.ReadsWithinList rd_7.reads (envAt envHw0 rd_7.depth tv kv) M0 := hdreads.1 _ rd_mem_7 tv kv
  have hagS : EnvGlobalAgree envS0 (envAt envS0 rd_7.depth tv kv) := (EnvGlobalAgree.refl envS0).envAt rd_7.depth tv kv
  have hagH : EnvGlobalAgree envHw0 (envAt envHw0 rd_7.depth tv kv) := (EnvGlobalAgree.refl envHw0).envAt rd_7.depth tv kv
  have hsh : EnvShiftAgree (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) := hsh0.envAt rd_7.depth tv kv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (t_29) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_216 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (t_30) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (t_31) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private def gemmEvalTbl : GemmEvalTable :=
  { dys := [d_0, d_1, d_2, d_3, d_4, d_5, d_6, d_7, d_8, d_9, d_10, d_11, d_12, d_13, d_14, d_15, d_16, d_17, d_18, d_19, d_20],
    mags := [m_0, m_1, m_2, m_3, m_4, m_5, m_6, m_7, m_8, m_9, m_10, m_11, m_12, m_13, m_14, m_15, m_16, m_17, m_18, m_19, m_20],
    zeroDy := 1, zeroMag := 1,
    leafRules := [(1016, .fp32, ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56)), 0, 0), (2, .fp32, ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange), (Dy.mk (Int.negSucc 2) (Int.ofNat 1)), (Dy.mk (Int.ofNat 3) (Int.ofNat 1)), 3, 3)],
    rdRules := [(0, 527, 0, .fp32, 0, 0), (1, 527, 0, .fp32, 0, 0), (2, 527, 0, .fp32, 0, 0), (3, 527, 0, .fp32, 0, 0), (0, 530, 0, .fp32, 0, 0), (1, 530, 0, .fp32, 0, 0), (2, 530, 0, .fp32, 0, 0), (3, 530, 0, .fp32, 0, 0)],
    famRules := [],
    fdotFp8Rules := [(0, 481, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (0, 493, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (0, 505, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (0, 517, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 481, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 493, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 505, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 517, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 481, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 493, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 505, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 517, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 481, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 493, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 505, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 517, 0, 3, .e4m3fn, 32, 2, 3, 2, 3)],
    mmaFp8Rules := [(.e4m3fn, 32, 2, 3, 1, 2, 3, 4, 4), (.e4m3fn, 32, 2, 3, 4, 2, 3, 5, 5), (.e4m3fn, 32, 2, 3, 5, 2, 3, 6, 6), (.e4m3fn, 32, 2, 3, 6, 2, 3, 7, 7)],
    fbinRules := [(.fp32, FBin.max, true, 7, 7, 1, 1, 8, 8), (.fp32, FBin.mul, true, 8, 8, 3, 3, 9, 9), (.fp32, FBin.add, true, 16, 16, 16, 16, 17, 17), (.fp32, FBin.mul, true, 0, 0, 17, 17, 18, 18), (.fp32, FBin.add, true, 18, 18, 18, 18, 19, 19), (.fp32, FBin.add, true, 19, 19, 19, 19, 20, 20)],
    ffmaRules := [(.fp32, true, 8, 8, 3, 3, 9, 9, 10, 10), (.fp32, true, 8, 8, 3, 3, 10, 10, 11, 11), (.fp32, true, 8, 8, 3, 3, 11, 11, 12, 12), (.fp32, true, 8, 8, 3, 3, 12, 12, 13, 13), (.fp32, true, 8, 8, 3, 3, 13, 13, 14, 14), (.fp32, true, 8, 8, 3, 3, 14, 14, 15, 15), (.fp32, true, 8, 8, 3, 3, 15, 15, 16, 16)],
    selpRules := [(0, 0, 1, 1, 0, 0), (3, 3, 1, 1, 3, 3), (18, 18, 18, 18, 18, 18), (19, 19, 19, 19, 19, 19)],
    cvtRules := [] }

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem gemmEvalTbl_rulesValid : gemmEvalTbl.rulesValid = true := by decide

private theorem gemmEvalTbl_leafOk : GemmEvalLeafOk summary gemmEvalTbl := (listAll_cons rfl (listAll_cons rfl listAll_nil))

set_option linter.unusedVariables false in
private theorem gemmEvalTbl_rdOk {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw) :
    GemmEvalRdOk summary gemmEvalTbl unspecified envS envHw M0 := (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_0 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_0_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_0 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_0_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_2 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_2_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_2 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_2_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_4 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_4_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_4 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_4_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_6 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_6_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_6 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_6_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_1 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_1_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_1 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_1_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_3 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_3_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_3 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_3_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_5 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_5_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_5 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_5_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) (listAll_cons (fun _ _ htNoR htNe hkNoR hkNe => ⟨rule_shift_readCall hruns hshRuns hagS hagH hsh rd_mem_7 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_7_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).1), rule_shift_magReadCall hruns hshRuns hagS hagH hsh rd_mem_7 htNoR htNe hkNoR hkNe (fun tv kv => (rd_gemm_7_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv).2)⟩) listAll_nil))))))))

set_option linter.unusedVariables false in
private theorem gemmEvalTbl_famOk {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw) :
    GemmEvalFamOk summary gemmEvalTbl unspecified envS envHw M0 := listAll_nil

set_option linter.unusedVariables false in
private theorem gemmEvalTbl_dotOk {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw) :
    GemmEvalDotFp8Ok summary gemmEvalTbl unspecified envS envHw M0 := (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_0 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_21 (fdot_x_0_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_0_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_1 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_30 (fdot_x_1_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_1_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_2 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_36 (fdot_x_2_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_2_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_3 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_42 (fdot_x_3_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_3_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_4 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_118 (fdot_x_4_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_4_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_5 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_119 (fdot_x_5_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_5_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_6 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_120 (fdot_x_6_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_6_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_7 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_121 (fdot_x_7_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_7_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_8 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_122 (fdot_x_8_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_8_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_9 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_123 (fdot_x_9_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_9_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_10 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_124 (fdot_x_10_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_10_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_11 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_125 (fdot_x_11_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_11_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_12 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_126 (fdot_x_12_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_12_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_13 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_127 (fdot_x_13_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_13_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_14 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_128 (fdot_x_14_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_14_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_15 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_129 (fdot_x_15_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_15_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) listAll_nil))))))))))))))))

private theorem ev_0_105 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_374) = some (18, 18) := by decide
private theorem ev_0_204 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_475) = some (18, 18) := by decide
private theorem ev_0_303 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_574) = some (18, 18) := by decide
private theorem ev_0_402 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_673) = some (18, 18) := by decide
private theorem ev_0_501 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_772) = some (18, 18) := by decide
private theorem ev_0_603 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_875) = some (18, 18) := by decide
private theorem ev_0_701 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_974) = some (18, 18) := by decide
private theorem ev_0_799 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1072) = some (18, 18) := by decide
private theorem ev_0_897 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1170) = some (18, 18) := by decide
private theorem ev_0_995 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1268) = some (18, 18) := by decide
private theorem ev_0_1097 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1370) = some (18, 18) := by decide
private theorem ev_0_1196 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1469) = some (18, 18) := by decide
private theorem ev_0_1295 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1568) = some (18, 18) := by decide
private theorem write_0_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_0 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_0.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_374) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_374) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_475) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_475) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_574) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_574) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_673) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_673) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_772) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_772) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_773) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_773) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_774) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_774) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_775) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_775) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_776) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_776) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_875) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_875) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_974) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_974) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1072) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1072) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1170) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1170) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1268) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1268) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1269) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1269) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1270) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1270) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1271) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1271) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1272) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1272) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1370) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1370) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1371) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1371) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1469) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1469) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1470) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1470) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1568) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1568) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1569) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1569) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1570) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1570) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1571) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1571) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1572) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1572) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_1573) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_1573) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_1573) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private theorem ev_1_105 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_1699) = some (18, 18) := by decide
private theorem ev_1_204 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_1798) = some (18, 18) := by decide
private theorem ev_1_303 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_1897) = some (18, 18) := by decide
private theorem ev_1_402 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_1996) = some (18, 18) := by decide
private theorem ev_1_501 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2095) = some (18, 18) := by decide
private theorem ev_1_603 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2197) = some (18, 18) := by decide
private theorem ev_1_701 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2295) = some (18, 18) := by decide
private theorem ev_1_799 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2393) = some (18, 18) := by decide
private theorem ev_1_897 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2491) = some (18, 18) := by decide
private theorem ev_1_995 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2589) = some (18, 18) := by decide
private theorem ev_1_1097 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2691) = some (18, 18) := by decide
private theorem ev_1_1196 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2790) = some (18, 18) := by decide
private theorem ev_1_1295 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2889) = some (18, 18) := by decide
private theorem write_1_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_1 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_1.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1699) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1699) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1798) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1798) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1897) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1897) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1996) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1996) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2095) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2095) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2096) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2096) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2097) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2097) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2098) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2098) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2099) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2099) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2197) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2197) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2295) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2295) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2393) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2393) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2491) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2491) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2589) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2589) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2590) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2590) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2591) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2591) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2592) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2592) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2593) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2593) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2691) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2691) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2692) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2692) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2790) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2790) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2791) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2791) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2889) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2889) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2890) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2890) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2891) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2891) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2892) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2892) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2893) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2893) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_2894) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_2894) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_2894) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private theorem ev_2_105 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_2996) = some (18, 18) := by decide
private theorem ev_2_204 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3014) = some (18, 18) := by decide
private theorem ev_2_303 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3032) = some (18, 18) := by decide
private theorem ev_2_402 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3050) = some (18, 18) := by decide
private theorem ev_2_501 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3068) = some (18, 18) := by decide
private theorem ev_2_603 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3090) = some (18, 18) := by decide
private theorem ev_2_701 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3108) = some (18, 18) := by decide
private theorem ev_2_799 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3126) = some (18, 18) := by decide
private theorem ev_2_897 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3144) = some (18, 18) := by decide
private theorem ev_2_995 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3162) = some (18, 18) := by decide
private theorem ev_2_1097 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3184) = some (18, 18) := by decide
private theorem ev_2_1196 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3203) = some (18, 18) := by decide
private theorem ev_2_1295 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3222) = some (18, 18) := by decide
private theorem write_2_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_2 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_2.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2996) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2996) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3014) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3014) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3032) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3032) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3068) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3068) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3069) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3069) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3070) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3070) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3071) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3071) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3072) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3072) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3090) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3090) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3108) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3108) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3126) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3126) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3144) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3144) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3162) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3162) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3163) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3163) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3164) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3164) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3165) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3165) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3166) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3166) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3184) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3184) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3185) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3185) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3203) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3203) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3204) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3204) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3222) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3222) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3223) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3223) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3224) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3224) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3225) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3225) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3226) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3226) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_3227) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_3227) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_3227) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private theorem ev_3_105 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3329) = some (18, 18) := by decide
private theorem ev_3_204 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3347) = some (18, 18) := by decide
private theorem ev_3_303 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3365) = some (18, 18) := by decide
private theorem ev_3_402 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3383) = some (18, 18) := by decide
private theorem ev_3_501 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3401) = some (18, 18) := by decide
private theorem ev_3_603 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3423) = some (18, 18) := by decide
private theorem ev_3_701 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3441) = some (18, 18) := by decide
private theorem ev_3_799 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3459) = some (18, 18) := by decide
private theorem ev_3_897 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3477) = some (18, 18) := by decide
private theorem ev_3_995 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3495) = some (18, 18) := by decide
private theorem ev_3_1097 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3517) = some (18, 18) := by decide
private theorem ev_3_1196 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3536) = some (18, 18) := by decide
private theorem ev_3_1295 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_3555) = some (18, 18) := by decide
private theorem write_3_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_3 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_3.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3329) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3329) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3365) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3365) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3383) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3383) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3401) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3401) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3402) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3402) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3403) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3403) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3404) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3404) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3405) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3405) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3423) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3423) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3441) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3441) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3459) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3459) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3477) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3477) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3495) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3495) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3496) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3496) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3497) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3497) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3498) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3498) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3499) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3499) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3517) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3517) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3518) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3518) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3536) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3536) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3537) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3537) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3555) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3555) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3556) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3556) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3557) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3557) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3558) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3558) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3559) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3559) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_3560) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_3560) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_3560) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private theorem ev_4_105 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3662) = some (18, 18) := by decide
private theorem ev_4_204 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3680) = some (18, 18) := by decide
private theorem ev_4_303 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3698) = some (18, 18) := by decide
private theorem ev_4_402 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3716) = some (18, 18) := by decide
private theorem ev_4_501 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3734) = some (18, 18) := by decide
private theorem ev_4_603 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3756) = some (18, 18) := by decide
private theorem ev_4_701 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3774) = some (18, 18) := by decide
private theorem ev_4_799 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3792) = some (18, 18) := by decide
private theorem ev_4_897 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3810) = some (18, 18) := by decide
private theorem ev_4_995 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3828) = some (18, 18) := by decide
private theorem ev_4_1097 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3850) = some (18, 18) := by decide
private theorem ev_4_1196 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3869) = some (18, 18) := by decide
private theorem ev_4_1295 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_3888) = some (18, 18) := by decide
private theorem write_4_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_4 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_4.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3662) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3662) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3680) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3680) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3698) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3698) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3716) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3716) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3734) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3734) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3735) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3735) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3736) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3736) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3737) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3737) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3738) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3738) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3756) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3756) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3774) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3774) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3792) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3792) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3810) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3810) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3828) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3828) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3829) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3829) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3830) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3830) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3831) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3831) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3832) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3832) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3850) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3850) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3851) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3851) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3869) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3869) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3870) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3870) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3888) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3888) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3889) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3889) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3890) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3890) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3891) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3891) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3892) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3892) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_3893) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_3893) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_3893) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private theorem ev_5_105 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_3995) = some (18, 18) := by decide
private theorem ev_5_204 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4013) = some (18, 18) := by decide
private theorem ev_5_303 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4031) = some (18, 18) := by decide
private theorem ev_5_402 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4049) = some (18, 18) := by decide
private theorem ev_5_501 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4067) = some (18, 18) := by decide
private theorem ev_5_603 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4089) = some (18, 18) := by decide
private theorem ev_5_701 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4107) = some (18, 18) := by decide
private theorem ev_5_799 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4125) = some (18, 18) := by decide
private theorem ev_5_897 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4143) = some (18, 18) := by decide
private theorem ev_5_995 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4161) = some (18, 18) := by decide
private theorem ev_5_1097 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4183) = some (18, 18) := by decide
private theorem ev_5_1196 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4202) = some (18, 18) := by decide
private theorem ev_5_1295 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_4221) = some (18, 18) := by decide
private theorem write_5_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_5 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_5.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3995) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3995) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4013) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4013) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4031) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4031) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4049) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4049) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4067) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4067) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4068) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4068) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4069) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4069) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4070) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4070) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4071) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4071) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4089) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4089) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4107) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4107) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4125) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4125) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4143) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4143) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4161) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4161) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4162) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4162) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4163) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4163) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4164) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4164) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4165) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4165) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4183) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4183) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4184) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4184) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4202) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4202) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4203) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4203) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4221) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4221) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4222) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4222) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4223) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4223) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4224) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4224) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4225) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4225) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_4226) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_4226) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_4226) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private theorem ev_6_105 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4328) = some (18, 18) := by decide
private theorem ev_6_204 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4346) = some (18, 18) := by decide
private theorem ev_6_303 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4364) = some (18, 18) := by decide
private theorem ev_6_402 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4382) = some (18, 18) := by decide
private theorem ev_6_501 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4400) = some (18, 18) := by decide
private theorem ev_6_603 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4422) = some (18, 18) := by decide
private theorem ev_6_701 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4440) = some (18, 18) := by decide
private theorem ev_6_799 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4458) = some (18, 18) := by decide
private theorem ev_6_897 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4476) = some (18, 18) := by decide
private theorem ev_6_995 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4494) = some (18, 18) := by decide
private theorem ev_6_1097 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4516) = some (18, 18) := by decide
private theorem ev_6_1196 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4535) = some (18, 18) := by decide
private theorem ev_6_1295 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4554) = some (18, 18) := by decide
private theorem write_6_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_6 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_6.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4328) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4328) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4346) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4346) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4364) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4364) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4382) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4382) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4400) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4400) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4401) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4401) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4402) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4402) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4403) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4403) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4404) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4404) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4422) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4422) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4440) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4440) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4458) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4458) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4476) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4476) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4494) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4494) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4495) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4495) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4496) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4496) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4497) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4497) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4498) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4498) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4516) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4516) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4517) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4517) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4535) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4535) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4536) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4536) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4554) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4554) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4555) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4555) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4556) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4556) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4557) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4557) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4558) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4558) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_4559) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_4559) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_4559) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private theorem ev_7_105 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4661) = some (18, 18) := by decide
private theorem ev_7_204 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4679) = some (18, 18) := by decide
private theorem ev_7_303 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4697) = some (18, 18) := by decide
private theorem ev_7_402 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4715) = some (18, 18) := by decide
private theorem ev_7_501 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4733) = some (18, 18) := by decide
private theorem ev_7_603 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4755) = some (18, 18) := by decide
private theorem ev_7_701 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4773) = some (18, 18) := by decide
private theorem ev_7_799 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4791) = some (18, 18) := by decide
private theorem ev_7_897 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4809) = some (18, 18) := by decide
private theorem ev_7_995 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4827) = some (18, 18) := by decide
private theorem ev_7_1097 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4849) = some (18, 18) := by decide
private theorem ev_7_1196 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4868) = some (18, 18) := by decide
private theorem ev_7_1295 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_4887) = some (18, 18) := by decide
private theorem write_7_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_7 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_7.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_105 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4661) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4661) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_105
  have hdm_204 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4679) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4679) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_204
  have hdm_303 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4697) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4697) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_303
  have hdm_402 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4715) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4715) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_402
  have hdm_501 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4733) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4733) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_501
  have hdm_502 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4734) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4734) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_402.1 hdm_501.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_402.2 hdm_501.2⟩
  have hdm_503 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4735) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4735) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_303.1 hdm_502.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_303.2 hdm_502.2⟩
  have hdm_504 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4736) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4736) := ⟨rule_shift_selpExact hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_130 hdm_204.1 hdm_503.1, rule_shift_magSelp hsh0 (exactDag_se 34).1 (exactDag_se 34).2 ck_131 hdm_204.2 hdm_503.2⟩
  have hdm_505 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4737) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4737) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_105.1 hdm_504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_105.2 hdm_504.2⟩
  have hdm_603 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4755) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4755) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_603
  have hdm_701 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4773) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4773) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_701
  have hdm_799 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4791) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4791) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_799
  have hdm_897 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4809) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4809) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_897
  have hdm_995 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4827) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4827) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_995
  have hdm_996 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4828) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4828) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_897.1 hdm_995.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_897.2 hdm_995.2⟩
  have hdm_997 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4829) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4829) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_799.1 hdm_996.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_799.2 hdm_996.2⟩
  have hdm_998 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4830) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4830) := ⟨rule_shift_selpExact hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_130 hdm_701.1 hdm_997.1, rule_shift_magSelp hsh0 (exactDag_se 51).1 (exactDag_se 51).2 ck_131 hdm_701.2 hdm_997.2⟩
  have hdm_999 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4831) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4831) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_603.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_603.2 hdm_998.2⟩
  have hdm_1097 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4849) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4849) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1097
  have hdm_1098 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4850) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4850) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1097.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1097.2 hdm_998.2⟩
  have hdm_1196 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4868) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4868) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1196
  have hdm_1197 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4869) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4869) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1196.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1196.2 hdm_998.2⟩
  have hdm_1295 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4887) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4887) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1295
  have hdm_1296 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4888) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4888) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_132 hdm_1295.1 hdm_998.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_133 hdm_1295.2 hdm_998.2⟩
  have hdm_1297 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4889) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4889) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1197.1 hdm_1296.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1197.2 hdm_1296.2⟩
  have hdm_1298 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4890) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4890) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_1098.1 hdm_1297.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_1098.2 hdm_1297.2⟩
  have hdm_1299 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4891) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4891) := ⟨rule_shift_selpExact hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_138 hdm_999.1 hdm_1298.1, rule_shift_magSelp hsh0 (exactDag_se 42).1 (exactDag_se 42).2 ck_139 hdm_999.2 hdm_1298.2⟩
  have hdm_1300 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_4892) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_4892) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_140 hdm_505.1 hdm_1299.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_141 hdm_505.2 hdm_1299.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_4892) := rule_shift_writeOne_dyMag hdm_1300.1 hdm_1300.2
  exact hw_0

private def WriteFitsAt (w : WriteSummary) : Prop :=
  ∃ ests : List WriteDyEst, !ests.isEmpty ∧ ests.all (·.Fits w.tolerance) = true ∧
    ∀ (unspecified : Unspecified ℝ), unspecified.WithinIsa → unspecified.TensorCoreModel →
      ∀ env M0, summary.ReadsWithin w env M0 → summary.ParamsWithin env M0 → ThreadIn summary.ntid env →
        summary.DefsRun unspecified env M0 → summary.DefsReadsWithin env M0 →
        w.guard.evalVal env M0 = some (.int 1) →
        ∃ est ∈ ests, est.Holds unspecified env M0 w.ptxValue

private theorem wf_nil : ∀ w ∈ ([] : List WriteSummary), WriteFitsAt w := fun _ h => nomatch h
private theorem wf_cons {x : WriteSummary} {xs : List WriteSummary} (hx : WriteFitsAt x) (hxs : ∀ w ∈ xs, WriteFitsAt w) : ∀ w ∈ x :: xs, WriteFitsAt w :=
  fun _ h => match List.mem_cons.mp h with | Or.inl rfl => hx | Or.inr h' => hxs _ h'
private theorem wf_append {xs ys : List WriteSummary} (hxs : ∀ w ∈ xs, WriteFitsAt w) (hys : ∀ w ∈ ys, WriteFitsAt w) : ∀ w ∈ xs ++ ys, WriteFitsAt w :=
  fun _ h => match List.mem_append.mp h with | Or.inl hx => hxs _ hx | Or.inr hy => hys _ hy

private theorem write_0_fits : WriteFitsAt w_0 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_0_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_1_fits : WriteFitsAt w_1 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_1_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_2_fits : WriteFitsAt w_2 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_2_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_3_fits : WriteFitsAt w_3 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_3_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_4_fits : WriteFitsAt w_4 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_4_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_5_fits : WriteFitsAt w_5 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_5_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_6_fits : WriteFitsAt w_6 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_6_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_7_fits : WriteFitsAt w_7 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_142), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_7_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem wf_chunk_0 : ∀ w ∈ ([w_0, w_1, w_2, w_3, w_4, w_5, w_6, w_7] : List WriteSummary), WriteFitsAt w := (wf_cons write_0_fits (wf_cons write_1_fits (wf_cons write_2_fits (wf_cons write_3_fits (wf_cons write_4_fits (wf_cons write_5_fits (wf_cons write_6_fits (wf_cons write_7_fits wf_nil))))))))

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  exact wf_chunk_0

#print axioms write_fits

end DeepGEMM.sm90_fp8_paged_mqa_logits.«0fe5864333».Numerics
