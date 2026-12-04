import Reconstruct.Numerics.GemmReplay
import DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `sm90_fp8_mqa_logits` (sm90, `eaf9e9d8fe`).

All floating-point / TensorCore GEMM magnitude-scaled bounds & tolerance inequalities
are verified strictly inside Lean's kernel via balanced `CheckTree` chunks (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics PtxSem.Symbolic.Reconstruct.Numerics.Gemm
open DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Numerics

namespace DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Numerics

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
private theorem fd_mem_16 : fd_16 ∈ summary.familyDefs := mem_of_idxFast 16 rfl
private theorem fd_mem_17 : fd_17 ∈ summary.familyDefs := mem_of_idxFast 17 rfl
private theorem fd_mem_18 : fd_18 ∈ summary.familyDefs := mem_of_idxFast 18 rfl
private theorem fd_mem_19 : fd_19 ∈ summary.familyDefs := mem_of_idxFast 19 rfl
private theorem fd_mem_20 : fd_20 ∈ summary.familyDefs := mem_of_idxFast 20 rfl
private theorem fd_mem_21 : fd_21 ∈ summary.familyDefs := mem_of_idxFast 21 rfl
private theorem fd_mem_22 : fd_22 ∈ summary.familyDefs := mem_of_idxFast 22 rfl
private theorem fd_mem_23 : fd_23 ∈ summary.familyDefs := mem_of_idxFast 23 rfl
private theorem fd_mem_24 : fd_24 ∈ summary.familyDefs := mem_of_idxFast 24 rfl
private theorem fd_mem_25 : fd_25 ∈ summary.familyDefs := mem_of_idxFast 25 rfl
private theorem fd_mem_26 : fd_26 ∈ summary.familyDefs := mem_of_idxFast 26 rfl
private theorem fd_mem_27 : fd_27 ∈ summary.familyDefs := mem_of_idxFast 27 rfl
private theorem fd_mem_28 : fd_28 ∈ summary.familyDefs := mem_of_idxFast 28 rfl
private theorem fd_mem_29 : fd_29 ∈ summary.familyDefs := mem_of_idxFast 29 rfl
private theorem fd_mem_30 : fd_30 ∈ summary.familyDefs := mem_of_idxFast 30 rfl
private theorem fd_mem_31 : fd_31 ∈ summary.familyDefs := mem_of_idxFast 31 rfl
private theorem fd_mem_32 : fd_32 ∈ summary.familyDefs := mem_of_idxFast 32 rfl
private theorem fd_mem_33 : fd_33 ∈ summary.familyDefs := mem_of_idxFast 33 rfl
private theorem fd_mem_34 : fd_34 ∈ summary.familyDefs := mem_of_idxFast 34 rfl
private theorem fd_mem_35 : fd_35 ∈ summary.familyDefs := mem_of_idxFast 35 rfl
private theorem fd_mem_36 : fd_36 ∈ summary.familyDefs := mem_of_idxFast 36 rfl
private theorem fd_mem_37 : fd_37 ∈ summary.familyDefs := mem_of_idxFast 37 rfl
private theorem fd_mem_38 : fd_38 ∈ summary.familyDefs := mem_of_idxFast 38 rfl
private theorem fd_mem_39 : fd_39 ∈ summary.familyDefs := mem_of_idxFast 39 rfl
private theorem fd_mem_40 : fd_40 ∈ summary.familyDefs := mem_of_idxFast 40 rfl
private theorem fd_mem_41 : fd_41 ∈ summary.familyDefs := mem_of_idxFast 41 rfl
private theorem fd_mem_42 : fd_42 ∈ summary.familyDefs := mem_of_idxFast 42 rfl
private theorem fd_mem_43 : fd_43 ∈ summary.familyDefs := mem_of_idxFast 43 rfl
private theorem fd_mem_44 : fd_44 ∈ summary.familyDefs := mem_of_idxFast 44 rfl
private theorem fd_mem_45 : fd_45 ∈ summary.familyDefs := mem_of_idxFast 45 rfl
private theorem fd_mem_46 : fd_46 ∈ summary.familyDefs := mem_of_idxFast 46 rfl
private theorem fd_mem_47 : fd_47 ∈ summary.familyDefs := mem_of_idxFast 47 rfl
private theorem fd_mem_48 : fd_48 ∈ summary.familyDefs := mem_of_idxFast 48 rfl
private theorem fd_mem_49 : fd_49 ∈ summary.familyDefs := mem_of_idxFast 49 rfl
private theorem fd_mem_50 : fd_50 ∈ summary.familyDefs := mem_of_idxFast 50 rfl
private theorem fd_mem_51 : fd_51 ∈ summary.familyDefs := mem_of_idxFast 51 rfl
private theorem fd_mem_52 : fd_52 ∈ summary.familyDefs := mem_of_idxFast 52 rfl
private theorem fd_mem_53 : fd_53 ∈ summary.familyDefs := mem_of_idxFast 53 rfl
private theorem fd_mem_54 : fd_54 ∈ summary.familyDefs := mem_of_idxFast 54 rfl
private theorem fd_mem_55 : fd_55 ∈ summary.familyDefs := mem_of_idxFast 55 rfl
private theorem fd_mem_56 : fd_56 ∈ summary.familyDefs := mem_of_idxFast 56 rfl
private theorem fd_mem_57 : fd_57 ∈ summary.familyDefs := mem_of_idxFast 57 rfl
private theorem fd_mem_58 : fd_58 ∈ summary.familyDefs := mem_of_idxFast 58 rfl
private theorem fd_mem_59 : fd_59 ∈ summary.familyDefs := mem_of_idxFast 59 rfl
private theorem fd_mem_60 : fd_60 ∈ summary.familyDefs := mem_of_idxFast 60 rfl
private theorem fd_mem_61 : fd_61 ∈ summary.familyDefs := mem_of_idxFast 61 rfl
private theorem fd_mem_62 : fd_62 ∈ summary.familyDefs := mem_of_idxFast 62 rfl
private theorem fd_mem_63 : fd_63 ∈ summary.familyDefs := mem_of_idxFast 63 rfl
private theorem fd_mem_64 : fd_64 ∈ summary.familyDefs := mem_of_idxFast 64 rfl
private theorem fd_mem_65 : fd_65 ∈ summary.familyDefs := mem_of_idxFast 65 rfl
private theorem fd_mem_66 : fd_66 ∈ summary.familyDefs := mem_of_idxFast 66 rfl
private theorem fd_mem_67 : fd_67 ∈ summary.familyDefs := mem_of_idxFast 67 rfl
private theorem fd_mem_68 : fd_68 ∈ summary.familyDefs := mem_of_idxFast 68 rfl
private theorem fd_mem_69 : fd_69 ∈ summary.familyDefs := mem_of_idxFast 69 rfl
private theorem fd_mem_70 : fd_70 ∈ summary.familyDefs := mem_of_idxFast 70 rfl
private theorem fd_mem_71 : fd_71 ∈ summary.familyDefs := mem_of_idxFast 71 rfl
private theorem fd_mem_72 : fd_72 ∈ summary.familyDefs := mem_of_idxFast 72 rfl
private theorem fd_mem_73 : fd_73 ∈ summary.familyDefs := mem_of_idxFast 73 rfl
private theorem fd_mem_74 : fd_74 ∈ summary.familyDefs := mem_of_idxFast 74 rfl
private theorem fd_mem_75 : fd_75 ∈ summary.familyDefs := mem_of_idxFast 75 rfl
private theorem fd_mem_76 : fd_76 ∈ summary.familyDefs := mem_of_idxFast 76 rfl
private theorem fd_mem_77 : fd_77 ∈ summary.familyDefs := mem_of_idxFast 77 rfl
private theorem fd_mem_78 : fd_78 ∈ summary.familyDefs := mem_of_idxFast 78 rfl
private theorem fd_mem_79 : fd_79 ∈ summary.familyDefs := mem_of_idxFast 79 rfl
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
  CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((!(({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).leRat (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56)))))) (CheckTree.leaf (checkMagOfDyEst d_0 m_0))) (CheckTree.node (CheckTree.leaf (checkSelpHull d_0 d_1 d_0)) (CheckTree.leaf (checkMagSelpHull m_0 m_1 m_0)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (isOpaqueTerm (SymTerm.unknown))) (CheckTree.leaf (d_1.rel.nonneg && d_1.abs.nonneg))) (CheckTree.node (CheckTree.leaf (m_1.valid)) (CheckTree.leaf ((!(({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).leRat (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 7) (Int.ofNat 6))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 7) (Int.ofNat 6))))) (CheckTree.leaf (checkMagOfDyEst d_2 m_2))) (CheckTree.node (CheckTree.leaf ((!(({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).leRat (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 3) (Int.ofNat 1)))))) (CheckTree.leaf (((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 3) (Int.ofNat 1))))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagOfDyEst d_3 m_3)) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_0 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_36) (t_40)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_493) == some 3))) (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_1 m_2 m_3 m_4 d_4)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_1 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_43) (t_46))) (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_4 m_2 m_3 m_5 d_5))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_2 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_49) (t_52))) (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_5 m_2 m_3 m_6 d_6)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_3 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_55) (t_58))) (CheckTree.leaf (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_6 m_2 m_3 m_7 d_7))) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.max) true false d_7 d_1 d_8)) (CheckTree.leaf (checkMagFbin .fp32 (FBin.max) true m_7 m_1 m_8))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_499) == some 1))) (CheckTree.leaf ((idxListLen (t_503) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_512) == some 3))) (CheckTree.leaf ((idxListLen (t_521) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_530) == some 3))) (CheckTree.leaf ((idxListLen (t_539) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_547) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_556) == some 3))) (CheckTree.leaf (checkFbinArith .fp32 (FBin.mul) true false d_8 d_3 d_9)))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagFbin .fp32 (FBin.mul) true m_8 m_3 m_9)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_9 d_10))) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_9 m_10)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_10 d_11)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_10 m_11)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_11 d_12))) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_11 m_12)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_12 d_13))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_12 m_13)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_13 d_14))) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_13 m_14)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_14 d_15)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_14 m_15)) (CheckTree.leaf (checkFfma .fp32 true false d_8 d_3 d_15 d_16))) (CheckTree.node (CheckTree.leaf (checkMagFfma .fp32 true m_8 m_3 m_15 m_16)) (CheckTree.leaf ((idxListLen (t_571) == some 3))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_554) == some 1))) (CheckTree.leaf ((idxListLen (t_578) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_585) == some 3))) (CheckTree.leaf ((idxListLen (t_592) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_599) == some 3))) (CheckTree.leaf ((idxListLen (t_606) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_613) == some 3))) (CheckTree.leaf ((idxListLen (t_620) == some 3)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.add) true false d_16 d_16 d_17)) (CheckTree.leaf (checkMagFbin .fp32 (FBin.add) true m_16 m_16 m_17))) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.mul) true false d_0 d_17 d_18)) (CheckTree.leaf (checkMagFbin .fp32 (FBin.mul) true m_0 m_17 m_18)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_20 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_124) (t_126)))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_21 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_128) (t_130))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_22 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_132) (t_134))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_23 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_136) (t_138)))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_40 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_204) (t_206))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_41 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_208) (t_210)))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_42 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_212) (t_214))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_43 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_216) (t_218))))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_60 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_284) (t_286))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_61 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_288) (t_290)))) (CheckTree.node (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_62 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_292) (t_294))) (CheckTree.leaf (checkReduceMsumDotFp8 summary fd_63 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_296) (t_298)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (checkSelpHull d_18 d_18 d_18)) (CheckTree.leaf (checkMagSelpHull m_18 m_18 m_18))) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.add) true false d_18 d_18 d_19)) (CheckTree.leaf (checkMagFbin .fp32 (FBin.add) true m_18 m_18 m_19)))) (CheckTree.node (CheckTree.node (CheckTree.leaf (checkSelpHull d_19 d_19 d_19)) (CheckTree.leaf (checkMagSelpHull m_19 m_19 m_19))) (CheckTree.node (CheckTree.leaf (checkFbinArith .fp32 (FBin.add) true false d_19 d_19 d_20)) (CheckTree.leaf (checkMagFbin .fp32 (FBin.add) true m_19 m_19 m_20)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf (WriteDyEst.Fits ((WriteDyEst.one .fp32 d_20 (some m_20))) (some (.scaled ({ num := (Int.ofNat 1), den := 50, den_nz := by decide, reduced := by decide } : ℚ) ({ num := (Int.ofNat 3), den := 5, den_nz := by decide, reduced := by decide } : ℚ))))) (CheckTree.leaf ((idxListLen (t_2037) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_2044) == some 3))) (CheckTree.leaf ((idxListLen (t_2051) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_2058) == some 3))) (CheckTree.leaf ((idxListLen (t_2065) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_2072) == some 3))) (CheckTree.leaf ((idxListLen (t_2079) == some 3)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_2086) == some 3))) (CheckTree.leaf ((idxListLen (t_2100) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_2106) == some 3))) (CheckTree.leaf ((idxListLen (t_2112) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_2118) == some 3))) (CheckTree.leaf ((idxListLen (t_2124) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_2130) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_2136) == some 3))) (CheckTree.leaf ((idxListLen (t_2142) == some 3))))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_3355) == some 3))) (CheckTree.leaf ((idxListLen (t_3364) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_3373) == some 3))) (CheckTree.leaf ((idxListLen (t_3382) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_3391) == some 3))) (CheckTree.leaf ((idxListLen (t_3400) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_3409) == some 3))) (CheckTree.leaf ((idxListLen (t_3418) == some 3)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_3433) == some 3))) (CheckTree.leaf ((idxListLen (t_3440) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_3447) == some 3))) (CheckTree.leaf ((idxListLen (t_3454) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_3461) == some 3))) (CheckTree.leaf ((idxListLen (t_3468) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_3475) == some 3))) (CheckTree.leaf ((idxListLen (t_3482) == some 3))))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_4883) == some 3))) (CheckTree.leaf ((idxListLen (t_4890) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_4897) == some 3))) (CheckTree.leaf ((idxListLen (t_4904) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_4911) == some 3))) (CheckTree.leaf ((idxListLen (t_4918) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_4925) == some 3))) (CheckTree.leaf ((idxListLen (t_4932) == some 3)))))) (CheckTree.node (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_4946) == some 3))) (CheckTree.leaf ((idxListLen (t_4952) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_4958) == some 3))) (CheckTree.leaf ((idxListLen (t_4964) == some 3))))) (CheckTree.node (CheckTree.node (CheckTree.leaf ((idxListLen (t_4970) == some 3))) (CheckTree.leaf ((idxListLen (t_4976) == some 3)))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_4982) == some 3))) (CheckTree.node (CheckTree.leaf ((idxListLen (t_4988) == some 3))) (CheckTree.leaf (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV)))))))))
set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem chk_0_ok : chk_0.allTrue = true := by decide
private theorem cG_0 (n : Nat) : chk_0.get n = true := CheckTree.get_of_allTrue chk_0_ok n

private theorem ck_0 : ((!(({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).leRat (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))))) = true := cG_0 0
private theorem ck_1 : (checkMagOfDyEst d_0 m_0) = true := cG_0 64
private theorem ck_2 : (checkSelpHull d_0 d_1 d_0) = true := cG_0 32
private theorem ck_3 : (checkMagSelpHull m_0 m_1 m_0) = true := cG_0 96
private theorem ck_4 : (isOpaqueTerm (SymTerm.unknown)) = true := cG_0 16
private theorem ck_5 : (d_1.rel.nonneg && d_1.abs.nonneg) = true := cG_0 80
private theorem ck_6 : (m_1.valid) = true := cG_0 48
private theorem ck_7 : ((!(({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).leRat (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 7) (Int.ofNat 6))))) = true := cG_0 112
private theorem ck_8 : (((Dy.mk (Int.negSucc 6) (Int.ofNat 6))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 7) (Int.ofNat 6)))) = true := cG_0 8
private theorem ck_9 : (checkMagOfDyEst d_2 m_2) = true := cG_0 72
private theorem ck_16 : ((!(({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).negInf && ((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).leRat (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).lo && Dy.ratLe (({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)).hi ((Dy.mk (Int.ofNat 3) (Int.ofNat 1))))) = true := cG_0 40
private theorem ck_17 : (((Dy.mk (Int.negSucc 2) (Int.ofNat 1))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 3) (Int.ofNat 1)))) = true := cG_0 104
private theorem ck_18 : (checkMagOfDyEst d_3 m_3) = true := cG_0 24
private theorem ck_21 : (checkReduceMsumDotFp8 summary fd_0 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_36) (t_40)) = true := cG_0 88
private theorem ck_24 : ((idxListLen (t_493) == some 3)) = true := cG_0 56
private theorem ck_25 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_1 m_2 m_3 m_4 d_4) = true := cG_0 120
private theorem ck_30 : (checkReduceMsumDotFp8 summary fd_1 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_43) (t_46)) = true := cG_0 4
private theorem ck_31 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_4 m_2 m_3 m_5 d_5) = true := cG_0 68
private theorem ck_36 : (checkReduceMsumDotFp8 summary fd_2 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_49) (t_52)) = true := cG_0 36
private theorem ck_37 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_5 m_2 m_3 m_6 d_6) = true := cG_0 100
private theorem ck_42 : (checkReduceMsumDotFp8 summary fd_3 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_55) (t_58)) = true := cG_0 20
private theorem ck_43 : (checkMmaAccDyMagFp8 .e4m3fn 32 d_2 d_3 m_6 m_2 m_3 m_7 d_7) = true := cG_0 84
private theorem ck_44 : (checkFbinArith .fp32 (FBin.max) true false d_7 d_1 d_8) = true := cG_0 52
private theorem ck_45 : (checkMagFbin .fp32 (FBin.max) true m_7 m_1 m_8) = true := cG_0 116
private theorem ck_50 : ((idxListLen (t_499) == some 1)) = true := cG_0 12
private theorem ck_53 : ((idxListLen (t_503) == some 3)) = true := cG_0 76
private theorem ck_56 : ((idxListLen (t_512) == some 3)) = true := cG_0 44
private theorem ck_59 : ((idxListLen (t_521) == some 3)) = true := cG_0 108
private theorem ck_62 : ((idxListLen (t_530) == some 3)) = true := cG_0 28
private theorem ck_65 : ((idxListLen (t_539) == some 3)) = true := cG_0 92
private theorem ck_68 : ((idxListLen (t_547) == some 3)) = true := cG_0 60
private theorem ck_71 : ((idxListLen (t_556) == some 3)) = true := cG_0 124
private theorem ck_72 : (checkFbinArith .fp32 (FBin.mul) true false d_8 d_3 d_9) = true := cG_0 252
private theorem ck_73 : (checkMagFbin .fp32 (FBin.mul) true m_8 m_3 m_9) = true := cG_0 2
private theorem ck_74 : (checkFfma .fp32 true false d_8 d_3 d_9 d_10) = true := cG_0 66
private theorem ck_75 : (checkMagFfma .fp32 true m_8 m_3 m_9 m_10) = true := cG_0 34
private theorem ck_76 : (checkFfma .fp32 true false d_8 d_3 d_10 d_11) = true := cG_0 98
private theorem ck_77 : (checkMagFfma .fp32 true m_8 m_3 m_10 m_11) = true := cG_0 18
private theorem ck_78 : (checkFfma .fp32 true false d_8 d_3 d_11 d_12) = true := cG_0 82
private theorem ck_79 : (checkMagFfma .fp32 true m_8 m_3 m_11 m_12) = true := cG_0 50
private theorem ck_80 : (checkFfma .fp32 true false d_8 d_3 d_12 d_13) = true := cG_0 114
private theorem ck_81 : (checkMagFfma .fp32 true m_8 m_3 m_12 m_13) = true := cG_0 10
private theorem ck_82 : (checkFfma .fp32 true false d_8 d_3 d_13 d_14) = true := cG_0 74
private theorem ck_83 : (checkMagFfma .fp32 true m_8 m_3 m_13 m_14) = true := cG_0 42
private theorem ck_84 : (checkFfma .fp32 true false d_8 d_3 d_14 d_15) = true := cG_0 106
private theorem ck_85 : (checkMagFfma .fp32 true m_8 m_3 m_14 m_15) = true := cG_0 26
private theorem ck_86 : (checkFfma .fp32 true false d_8 d_3 d_15 d_16) = true := cG_0 90
private theorem ck_87 : (checkMagFfma .fp32 true m_8 m_3 m_15 m_16) = true := cG_0 58
private theorem ck_90 : ((idxListLen (t_571) == some 3)) = true := cG_0 122
private theorem ck_93 : ((idxListLen (t_554) == some 1)) = true := cG_0 6
private theorem ck_96 : ((idxListLen (t_578) == some 3)) = true := cG_0 70
private theorem ck_99 : ((idxListLen (t_585) == some 3)) = true := cG_0 38
private theorem ck_102 : ((idxListLen (t_592) == some 3)) = true := cG_0 102
private theorem ck_105 : ((idxListLen (t_599) == some 3)) = true := cG_0 22
private theorem ck_108 : ((idxListLen (t_606) == some 3)) = true := cG_0 86
private theorem ck_111 : ((idxListLen (t_613) == some 3)) = true := cG_0 54
private theorem ck_114 : ((idxListLen (t_620) == some 3)) = true := cG_0 118
private theorem ck_115 : (checkFbinArith .fp32 (FBin.add) true false d_16 d_16 d_17) = true := cG_0 14
private theorem ck_116 : (checkMagFbin .fp32 (FBin.add) true m_16 m_16 m_17) = true := cG_0 78
private theorem ck_117 : (checkFbinArith .fp32 (FBin.mul) true false d_0 d_17 d_18) = true := cG_0 46
private theorem ck_118 : (checkMagFbin .fp32 (FBin.mul) true m_0 m_17 m_18) = true := cG_0 110
private theorem ck_119 : (((Dy.mk (Int.ofNat 0) (Int.ofNat 0))).le Dy.zero && Dy.zero.le ((Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56)))) = true := cG_0 30
private theorem ck_124 : (checkReduceMsumDotFp8 summary fd_20 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_124) (t_126)) = true := cG_0 94
private theorem ck_125 : (checkReduceMsumDotFp8 summary fd_21 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_128) (t_130)) = true := cG_0 62
private theorem ck_126 : (checkReduceMsumDotFp8 summary fd_22 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_132) (t_134)) = true := cG_0 126
private theorem ck_127 : (checkReduceMsumDotFp8 summary fd_23 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_136) (t_138)) = true := cG_0 254
private theorem ck_128 : (checkReduceMsumDotFp8 summary fd_40 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_204) (t_206)) = true := cG_0 1
private theorem ck_129 : (checkReduceMsumDotFp8 summary fd_41 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_208) (t_210)) = true := cG_0 65
private theorem ck_130 : (checkReduceMsumDotFp8 summary fd_42 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_212) (t_214)) = true := cG_0 33
private theorem ck_131 : (checkReduceMsumDotFp8 summary fd_43 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_216) (t_218)) = true := cG_0 97
private theorem ck_132 : (checkReduceMsumDotFp8 summary fd_60 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_284) (t_286)) = true := cG_0 17
private theorem ck_133 : (checkReduceMsumDotFp8 summary fd_61 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_288) (t_290)) = true := cG_0 81
private theorem ck_134 : (checkReduceMsumDotFp8 summary fd_62 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_292) (t_294)) = true := cG_0 49
private theorem ck_135 : (checkReduceMsumDotFp8 summary fd_63 0 (Int.ofNat 0) (Int.ofNat 32) .e4m3fn (t_296) (t_298)) = true := cG_0 113
private theorem ck_136 : (checkSelpHull d_18 d_18 d_18) = true := cG_0 9
private theorem ck_137 : (checkMagSelpHull m_18 m_18 m_18) = true := cG_0 73
private theorem ck_138 : (checkFbinArith .fp32 (FBin.add) true false d_18 d_18 d_19) = true := cG_0 41
private theorem ck_139 : (checkMagFbin .fp32 (FBin.add) true m_18 m_18 m_19) = true := cG_0 105
private theorem ck_144 : (checkSelpHull d_19 d_19 d_19) = true := cG_0 25
private theorem ck_145 : (checkMagSelpHull m_19 m_19 m_19) = true := cG_0 89
private theorem ck_146 : (checkFbinArith .fp32 (FBin.add) true false d_19 d_19 d_20) = true := cG_0 57
private theorem ck_147 : (checkMagFbin .fp32 (FBin.add) true m_19 m_19 m_20) = true := cG_0 121
private theorem ck_148 : (WriteDyEst.Fits ((WriteDyEst.one .fp32 d_20 (some m_20))) (some (.scaled ({ num := (Int.ofNat 1), den := 50, den_nz := by decide, reduced := by decide } : ℚ) ({ num := (Int.ofNat 3), den := 5, den_nz := by decide, reduced := by decide } : ℚ)))) = true := cG_0 5
private theorem ck_151 : ((idxListLen (t_2037) == some 3)) = true := cG_0 69
private theorem ck_154 : ((idxListLen (t_2044) == some 3)) = true := cG_0 37
private theorem ck_157 : ((idxListLen (t_2051) == some 3)) = true := cG_0 101
private theorem ck_160 : ((idxListLen (t_2058) == some 3)) = true := cG_0 21
private theorem ck_163 : ((idxListLen (t_2065) == some 3)) = true := cG_0 85
private theorem ck_166 : ((idxListLen (t_2072) == some 3)) = true := cG_0 53
private theorem ck_169 : ((idxListLen (t_2079) == some 3)) = true := cG_0 117
private theorem ck_172 : ((idxListLen (t_2086) == some 3)) = true := cG_0 13
private theorem ck_175 : ((idxListLen (t_2100) == some 3)) = true := cG_0 77
private theorem ck_178 : ((idxListLen (t_2106) == some 3)) = true := cG_0 45
private theorem ck_181 : ((idxListLen (t_2112) == some 3)) = true := cG_0 109
private theorem ck_184 : ((idxListLen (t_2118) == some 3)) = true := cG_0 29
private theorem ck_187 : ((idxListLen (t_2124) == some 3)) = true := cG_0 93
private theorem ck_190 : ((idxListLen (t_2130) == some 3)) = true := cG_0 61
private theorem ck_193 : ((idxListLen (t_2136) == some 3)) = true := cG_0 125
private theorem ck_196 : ((idxListLen (t_2142) == some 3)) = true := cG_0 253
private theorem ck_199 : ((idxListLen (t_3355) == some 3)) = true := cG_0 3
private theorem ck_202 : ((idxListLen (t_3364) == some 3)) = true := cG_0 67
private theorem ck_205 : ((idxListLen (t_3373) == some 3)) = true := cG_0 35
private theorem ck_208 : ((idxListLen (t_3382) == some 3)) = true := cG_0 99
private theorem ck_211 : ((idxListLen (t_3391) == some 3)) = true := cG_0 19
private theorem ck_214 : ((idxListLen (t_3400) == some 3)) = true := cG_0 83
private theorem ck_217 : ((idxListLen (t_3409) == some 3)) = true := cG_0 51
private theorem ck_220 : ((idxListLen (t_3418) == some 3)) = true := cG_0 115
private theorem ck_223 : ((idxListLen (t_3433) == some 3)) = true := cG_0 11
private theorem ck_226 : ((idxListLen (t_3440) == some 3)) = true := cG_0 75
private theorem ck_229 : ((idxListLen (t_3447) == some 3)) = true := cG_0 43
private theorem ck_232 : ((idxListLen (t_3454) == some 3)) = true := cG_0 107
private theorem ck_235 : ((idxListLen (t_3461) == some 3)) = true := cG_0 27
private theorem ck_238 : ((idxListLen (t_3468) == some 3)) = true := cG_0 91
private theorem ck_241 : ((idxListLen (t_3475) == some 3)) = true := cG_0 59
private theorem ck_244 : ((idxListLen (t_3482) == some 3)) = true := cG_0 123
private theorem ck_247 : ((idxListLen (t_4883) == some 3)) = true := cG_0 7
private theorem ck_250 : ((idxListLen (t_4890) == some 3)) = true := cG_0 71
private theorem ck_253 : ((idxListLen (t_4897) == some 3)) = true := cG_0 39
private theorem ck_256 : ((idxListLen (t_4904) == some 3)) = true := cG_0 103
private theorem ck_259 : ((idxListLen (t_4911) == some 3)) = true := cG_0 23
private theorem ck_262 : ((idxListLen (t_4918) == some 3)) = true := cG_0 87
private theorem ck_265 : ((idxListLen (t_4925) == some 3)) = true := cG_0 55
private theorem ck_268 : ((idxListLen (t_4932) == some 3)) = true := cG_0 119
private theorem ck_271 : ((idxListLen (t_4946) == some 3)) = true := cG_0 15
private theorem ck_274 : ((idxListLen (t_4952) == some 3)) = true := cG_0 79
private theorem ck_277 : ((idxListLen (t_4958) == some 3)) = true := cG_0 47
private theorem ck_280 : ((idxListLen (t_4964) == some 3)) = true := cG_0 111
private theorem ck_283 : ((idxListLen (t_4970) == some 3)) = true := cG_0 31
private theorem ck_286 : ((idxListLen (t_4976) == some 3)) = true := cG_0 95
private theorem ck_289 : ((idxListLen (t_4982) == some 3)) = true := cG_0 63
private theorem ck_292 : ((idxListLen (t_4988) == some 3)) = true := cG_0 127
private theorem ck_293 : (checkExactDagShiftExact exactF1 exactF2 exactF3 exactV) = true := cG_0 255

private theorem exactDag_se (i : Nat) : ShiftExact (dagTerm exactDag i) := decodeExactDag_shiftExact (f1s := exactF1) (f2s := exactF2) (f3s := exactF3) (vs := exactV) ck_293 i

private theorem se_5 : ShiftExact (t_1) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_95 : ShiftExact (t_9) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_181 : ShiftExact (t_17) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_266 : ShiftExact (t_25) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_357 : ShiftExact (t_5) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_362 : ShiftExact (t_13) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_367 : ShiftExact (t_21) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_372 : ShiftExact (t_29) := (se1 rfl (se2 rfl (seV rfl) (seV rfl)))
private theorem se_544 : ShiftExact (t_33) := (se2 rfl (se2 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)) (seC _)) (se2 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)) (seC _)))
private theorem se_551 : ShiftExact (t_34) := (se2 rfl (se2 rfl (se2 rfl se_544 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_554 : ShiftExact (t_37) := (se2 rfl (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)) (seC _))
private theorem se_561 : ShiftExact (t_38) := (se2 rfl (se2 rfl (se2 rfl se_554 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_565 : ShiftExact (t_492) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_571 : ShiftExact (t_41) := (se2 rfl (se2 rfl (se2 rfl se_544 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_578 : ShiftExact (t_44) := (se2 rfl (se2 rfl (se2 rfl se_554 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_583 : ShiftExact (t_47) := (se2 rfl (se2 rfl (se2 rfl se_544 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_590 : ShiftExact (t_50) := (se2 rfl (se2 rfl (se2 rfl se_554 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_595 : ShiftExact (t_53) := (se2 rfl (se2 rfl (se2 rfl se_544 (se2 rfl (seV rfl) (seC _))) (seC _)) (seV rfl))
private theorem se_602 : ShiftExact (t_56) := (se2 rfl (se2 rfl (se2 rfl se_554 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seV rfl))) (seC _)) (seV rfl))
private theorem se_607 : ShiftExact (t_502) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_611 : ShiftExact (t_511) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_614 : ShiftExact (t_520) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_618 : ShiftExact (t_529) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_621 : ShiftExact (t_538) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_623 : ShiftExact (t_546) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_627 : ShiftExact (t_555) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_638 : ShiftExact (t_638) := (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _))
private theorem se_642 : ShiftExact (t_639) := (se2 rfl se_638 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)))
private theorem se_645 : ShiftExact (t_1103) := (se2 rfl se_638 (se2 rfl (se2 rfl (seV rfl) (seC _)) (seC _)))
private theorem se_650 : ShiftExact (t_1218) := (se2 rfl (se2 rfl (se2 rfl se_645 (seC _)) (seC _)) (se2 rfl (se2 rfl se_645 (seC _)) (seC _)))
private theorem se_651 : ShiftExact (t_2036) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_653 : ShiftExact (t_2043) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_655 : ShiftExact (t_2050) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_657 : ShiftExact (t_2057) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_659 : ShiftExact (t_2064) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_661 : ShiftExact (t_2071) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_663 : ShiftExact (t_2078) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_665 : ShiftExact (t_2085) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_677 : ShiftExact (t_3354) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_681 : ShiftExact (t_3363) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_685 : ShiftExact (t_3372) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_689 : ShiftExact (t_3381) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_693 : ShiftExact (t_3390) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_697 : ShiftExact (t_3399) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_700 : ShiftExact (t_3408) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_704 : ShiftExact (t_3417) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_714 : ShiftExact (t_4882) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_716 : ShiftExact (t_4889) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_718 : ShiftExact (t_4896) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_720 : ShiftExact (t_4903) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_722 : ShiftExact (t_4910) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_724 : ShiftExact (t_4917) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_726 : ShiftExact (t_4924) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))
private theorem se_728 : ShiftExact (t_4931) := (se2 rfl (seC _) (se2 rfl (seC _) (seC _)))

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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (t_364) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (t_365) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_0.depth tv kv nv) (envAtElem envHw0 wg_0.depth tv kv nv) M0 .e4m3fn (t_366) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (t_368) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (t_369) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_1.depth tv kv nv) (envAtElem envHw0 wg_1.depth tv kv nv) M0 .e4m3fn (t_370) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_35) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_35) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_0 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_551).1 (se_551).2 (wg_gemm_0_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_39) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_0.depth tv kv fd_0.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_0.depth tv kv fd_0.indices isv) v) M0 .e4m3fn (t_39) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_1 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_561).1 (se_561).2 (wg_gemm_1_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (t_372) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (t_373) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_2.depth tv kv nv) (envAtElem envHw0 wg_2.depth tv kv nv) M0 .e4m3fn (t_374) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (t_376) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (t_377) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_3.depth tv kv nv) (envAtElem envHw0 wg_3.depth tv kv nv) M0 .e4m3fn (t_378) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_42) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_42) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_2 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_571).1 (se_571).2 (wg_gemm_2_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_45) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_1.depth tv kv fd_1.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_1.depth tv kv fd_1.indices isv) v) M0 .e4m3fn (t_45) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_3 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_578).1 (se_578).2 (wg_gemm_3_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (t_380) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (t_381) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_4.depth tv kv nv) (envAtElem envHw0 wg_4.depth tv kv nv) M0 .e4m3fn (t_382) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (t_384) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (t_385) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_5.depth tv kv nv) (envAtElem envHw0 wg_5.depth tv kv nv) M0 .e4m3fn (t_386) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_48) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_48) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_4 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_583).1 (se_583).2 (wg_gemm_4_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_51) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_2.depth tv kv fd_2.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_2.depth tv kv fd_2.indices isv) v) M0 .e4m3fn (t_51) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_5 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_590).1 (se_590).2 (wg_gemm_5_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (t_388) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (t_389) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_6.depth tv kv nv) (envAtElem envHw0 wg_6.depth tv kv nv) M0 .e4m3fn (t_390) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (t_392) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (t_393) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_7.depth tv kv nv) (envAtElem envHw0 wg_7.depth tv kv nv) M0 .e4m3fn (t_394) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_54) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_54) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_6 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_595).1 (se_595).2 (wg_gemm_6_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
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
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_57) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .e4m3fn (t_57) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_7 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_602).1 (se_602).2 (wg_gemm_7_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_58) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_3.depth tv kv fd_3.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_3.depth tv kv fd_3.indices isv) v) M0 .fp32 (t_58) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fam_gemm_4_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_4.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 .fp32 fd_4.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 .fp32 fd_4.body := by
  have hreads : summary.ReadsWithinList fd_4.reads (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 := hdreads.2.1 _ fd_mem_4 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_4.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_4.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) := hsh0.envAtIndices fd_4.depth tv kv fd_4.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 .fp32 (t_60) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 .fp32 (t_61) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_4.depth tv kv fd_4.indices isv) (envAtIndices envHw0 fd_4.depth tv kv fd_4.indices isv) M0 .fp32 (t_62) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_5_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_5.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 .fp32 fd_5.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 .fp32 fd_5.body := by
  have hreads : summary.ReadsWithinList fd_5.reads (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 := hdreads.2.1 _ fd_mem_5 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_5.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_5.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) := hsh0.envAtIndices fd_5.depth tv kv fd_5.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 .fp32 (t_64) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 .fp32 (t_65) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_5.depth tv kv fd_5.indices isv) (envAtIndices envHw0 fd_5.depth tv kv fd_5.indices isv) M0 .fp32 (t_66) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_6_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_6.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 .fp32 fd_6.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 .fp32 fd_6.body := by
  have hreads : summary.ReadsWithinList fd_6.reads (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 := hdreads.2.1 _ fd_mem_6 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_6.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_6.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) := hsh0.envAtIndices fd_6.depth tv kv fd_6.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 .fp32 (t_68) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 .fp32 (t_69) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_6.depth tv kv fd_6.indices isv) (envAtIndices envHw0 fd_6.depth tv kv fd_6.indices isv) M0 .fp32 (t_70) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_7_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_7.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 .fp32 fd_7.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 .fp32 fd_7.body := by
  have hreads : summary.ReadsWithinList fd_7.reads (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 := hdreads.2.1 _ fd_mem_7 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_7.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_7.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) := hsh0.envAtIndices fd_7.depth tv kv fd_7.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 .fp32 (t_72) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 .fp32 (t_73) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_7.depth tv kv fd_7.indices isv) (envAtIndices envHw0 fd_7.depth tv kv fd_7.indices isv) M0 .fp32 (t_74) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_8_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_8.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 .fp32 fd_8.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 .fp32 fd_8.body := by
  have hreads : summary.ReadsWithinList fd_8.reads (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 := hdreads.2.1 _ fd_mem_8 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_8.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_8.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) := hsh0.envAtIndices fd_8.depth tv kv fd_8.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 .fp32 (t_76) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 .fp32 (t_77) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_8.depth tv kv fd_8.indices isv) (envAtIndices envHw0 fd_8.depth tv kv fd_8.indices isv) M0 .fp32 (t_78) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_9_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_9.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 .fp32 fd_9.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 .fp32 fd_9.body := by
  have hreads : summary.ReadsWithinList fd_9.reads (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 := hdreads.2.1 _ fd_mem_9 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_9.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_9.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) := hsh0.envAtIndices fd_9.depth tv kv fd_9.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 .fp32 (t_80) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 .fp32 (t_81) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_9.depth tv kv fd_9.indices isv) (envAtIndices envHw0 fd_9.depth tv kv fd_9.indices isv) M0 .fp32 (t_82) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_10_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_10.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 .fp32 fd_10.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 .fp32 fd_10.body := by
  have hreads : summary.ReadsWithinList fd_10.reads (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 := hdreads.2.1 _ fd_mem_10 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_10.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_10.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) := hsh0.envAtIndices fd_10.depth tv kv fd_10.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 .fp32 (t_84) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 .fp32 (t_85) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_10.depth tv kv fd_10.indices isv) (envAtIndices envHw0 fd_10.depth tv kv fd_10.indices isv) M0 .fp32 (t_86) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_11_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_11.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 .fp32 fd_11.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 .fp32 fd_11.body := by
  have hreads : summary.ReadsWithinList fd_11.reads (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 := hdreads.2.1 _ fd_mem_11 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_11.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_11.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) := hsh0.envAtIndices fd_11.depth tv kv fd_11.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 .fp32 (t_88) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 .fp32 (t_89) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_11.depth tv kv fd_11.indices isv) (envAtIndices envHw0 fd_11.depth tv kv fd_11.indices isv) M0 .fp32 (t_90) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_2.depth tv kv) (envAt envHw0 rd_2.depth tv kv) M0 .fp32 (t_9) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_95 ck_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (t_396) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (t_397) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_8.depth tv kv nv) (envAtElem envHw0 wg_8.depth tv kv nv) M0 .e4m3fn (t_398) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (t_400) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (t_401) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_9.depth tv kv nv) (envAtElem envHw0 wg_9.depth tv kv nv) M0 .e4m3fn (t_402) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_20_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_20.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_124) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_124) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_20.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_20.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) := hsh0.envAtIndices fd_20.depth tv kv fd_20.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .e4m3fn (t_123) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .e4m3fn (t_123) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_8 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_551).1 (se_551).2 (wg_gemm_8_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_124) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_124) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_20_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_20.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_126) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_126) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_20.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_20.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) := hsh0.envAtIndices fd_20.depth tv kv fd_20.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .e4m3fn (t_125) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .e4m3fn (t_125) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_9 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_561).1 (se_561).2 (wg_gemm_9_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_126) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_20.depth tv kv fd_20.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_20.depth tv kv fd_20.indices isv) v) M0 .fp32 (t_126) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (t_404) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (t_405) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_10.depth tv kv nv) (envAtElem envHw0 wg_10.depth tv kv nv) M0 .e4m3fn (t_406) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (t_408) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (t_409) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_11.depth tv kv nv) (envAtElem envHw0 wg_11.depth tv kv nv) M0 .e4m3fn (t_410) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_21_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_21.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_128) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_128) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_21.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_21.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) := hsh0.envAtIndices fd_21.depth tv kv fd_21.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .e4m3fn (t_127) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .e4m3fn (t_127) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_10 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_571).1 (se_571).2 (wg_gemm_10_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_128) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_128) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_21_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_21.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_130) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_130) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_21.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_21.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) := hsh0.envAtIndices fd_21.depth tv kv fd_21.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .e4m3fn (t_129) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .e4m3fn (t_129) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_11 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_578).1 (se_578).2 (wg_gemm_11_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_130) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_21.depth tv kv fd_21.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_21.depth tv kv fd_21.indices isv) v) M0 .fp32 (t_130) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (t_412) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (t_413) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_12.depth tv kv nv) (envAtElem envHw0 wg_12.depth tv kv nv) M0 .e4m3fn (t_414) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (t_416) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (t_417) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_13.depth tv kv nv) (envAtElem envHw0 wg_13.depth tv kv nv) M0 .e4m3fn (t_418) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_22_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_22.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_132) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_132) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_22.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_22.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) := hsh0.envAtIndices fd_22.depth tv kv fd_22.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .e4m3fn (t_131) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .e4m3fn (t_131) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_12 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_583).1 (se_583).2 (wg_gemm_12_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_132) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_132) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_22_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_22.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_134) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_134) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_22.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_22.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) := hsh0.envAtIndices fd_22.depth tv kv fd_22.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .e4m3fn (t_133) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .e4m3fn (t_133) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_13 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_590).1 (se_590).2 (wg_gemm_13_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_134) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_22.depth tv kv fd_22.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_22.depth tv kv fd_22.indices isv) v) M0 .fp32 (t_134) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (t_420) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (t_421) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_14.depth tv kv nv) (envAtElem envHw0 wg_14.depth tv kv nv) M0 .e4m3fn (t_422) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (t_424) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (t_425) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_15.depth tv kv nv) (envAtElem envHw0 wg_15.depth tv kv nv) M0 .e4m3fn (t_426) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_23_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_23.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_136) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_136) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_23.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_23.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) := hsh0.envAtIndices fd_23.depth tv kv fd_23.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .e4m3fn (t_135) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .e4m3fn (t_135) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_14 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_595).1 (se_595).2 (wg_gemm_14_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_136) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_136) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_23_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_23.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_138) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_138) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_23.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_23.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) := hsh0.envAtIndices fd_23.depth tv kv fd_23.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .e4m3fn (t_137) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .e4m3fn (t_137) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_15 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_602).1 (se_602).2 (wg_gemm_15_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_138) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_23.depth tv kv fd_23.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_23.depth tv kv fd_23.indices isv) v) M0 .fp32 (t_138) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fam_gemm_24_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_24.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 .fp32 fd_24.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 .fp32 fd_24.body := by
  have hreads : summary.ReadsWithinList fd_24.reads (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 := hdreads.2.1 _ fd_mem_24 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_24.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_24.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) := hsh0.envAtIndices fd_24.depth tv kv fd_24.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 .fp32 (t_140) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 .fp32 (t_141) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_24.depth tv kv fd_24.indices isv) (envAtIndices envHw0 fd_24.depth tv kv fd_24.indices isv) M0 .fp32 (t_142) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_25_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_25.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 .fp32 fd_25.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 .fp32 fd_25.body := by
  have hreads : summary.ReadsWithinList fd_25.reads (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 := hdreads.2.1 _ fd_mem_25 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_25.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_25.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) := hsh0.envAtIndices fd_25.depth tv kv fd_25.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 .fp32 (t_144) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 .fp32 (t_145) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_25.depth tv kv fd_25.indices isv) (envAtIndices envHw0 fd_25.depth tv kv fd_25.indices isv) M0 .fp32 (t_146) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_26_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_26.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 .fp32 fd_26.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 .fp32 fd_26.body := by
  have hreads : summary.ReadsWithinList fd_26.reads (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 := hdreads.2.1 _ fd_mem_26 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_26.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_26.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) := hsh0.envAtIndices fd_26.depth tv kv fd_26.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 .fp32 (t_148) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 .fp32 (t_149) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_26.depth tv kv fd_26.indices isv) (envAtIndices envHw0 fd_26.depth tv kv fd_26.indices isv) M0 .fp32 (t_150) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_27_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_27.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 .fp32 fd_27.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 .fp32 fd_27.body := by
  have hreads : summary.ReadsWithinList fd_27.reads (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 := hdreads.2.1 _ fd_mem_27 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_27.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_27.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) := hsh0.envAtIndices fd_27.depth tv kv fd_27.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 .fp32 (t_152) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 .fp32 (t_153) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_27.depth tv kv fd_27.indices isv) (envAtIndices envHw0 fd_27.depth tv kv fd_27.indices isv) M0 .fp32 (t_154) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_28_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_28.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 .fp32 fd_28.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 .fp32 fd_28.body := by
  have hreads : summary.ReadsWithinList fd_28.reads (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 := hdreads.2.1 _ fd_mem_28 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_28.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_28.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) := hsh0.envAtIndices fd_28.depth tv kv fd_28.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 .fp32 (t_156) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 .fp32 (t_157) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_28.depth tv kv fd_28.indices isv) (envAtIndices envHw0 fd_28.depth tv kv fd_28.indices isv) M0 .fp32 (t_158) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_29_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_29.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 .fp32 fd_29.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 .fp32 fd_29.body := by
  have hreads : summary.ReadsWithinList fd_29.reads (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 := hdreads.2.1 _ fd_mem_29 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_29.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_29.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) := hsh0.envAtIndices fd_29.depth tv kv fd_29.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 .fp32 (t_160) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 .fp32 (t_161) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_29.depth tv kv fd_29.indices isv) (envAtIndices envHw0 fd_29.depth tv kv fd_29.indices isv) M0 .fp32 (t_162) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_30_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_30.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 .fp32 fd_30.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 .fp32 fd_30.body := by
  have hreads : summary.ReadsWithinList fd_30.reads (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 := hdreads.2.1 _ fd_mem_30 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_30.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_30.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) := hsh0.envAtIndices fd_30.depth tv kv fd_30.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 .fp32 (t_164) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 .fp32 (t_165) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_30.depth tv kv fd_30.indices isv) (envAtIndices envHw0 fd_30.depth tv kv fd_30.indices isv) M0 .fp32 (t_166) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_31_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_31.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 .fp32 fd_31.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 .fp32 fd_31.body := by
  have hreads : summary.ReadsWithinList fd_31.reads (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 := hdreads.2.1 _ fd_mem_31 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_31.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_31.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) := hsh0.envAtIndices fd_31.depth tv kv fd_31.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 .fp32 (t_168) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 .fp32 (t_169) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_31.depth tv kv fd_31.indices isv) (envAtIndices envHw0 fd_31.depth tv kv fd_31.indices isv) M0 .fp32 (t_170) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_4.depth tv kv) (envAt envHw0 rd_4.depth tv kv) M0 .fp32 (t_17) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_181 ck_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (t_428) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (t_429) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_16.depth tv kv nv) (envAtElem envHw0 wg_16.depth tv kv nv) M0 .e4m3fn (t_430) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (t_432) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (t_433) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_17.depth tv kv nv) (envAtElem envHw0 wg_17.depth tv kv nv) M0 .e4m3fn (t_434) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_40_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_40.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_204) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_204) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_40.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_40.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) := hsh0.envAtIndices fd_40.depth tv kv fd_40.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .e4m3fn (t_203) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .e4m3fn (t_203) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_16 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_551).1 (se_551).2 (wg_gemm_16_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_204) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_204) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_40_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_40.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_206) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_206) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_40.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_40.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) := hsh0.envAtIndices fd_40.depth tv kv fd_40.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .e4m3fn (t_205) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .e4m3fn (t_205) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_17 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_561).1 (se_561).2 (wg_gemm_17_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_206) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_40.depth tv kv fd_40.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_40.depth tv kv fd_40.indices isv) v) M0 .fp32 (t_206) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (t_436) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (t_437) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_18.depth tv kv nv) (envAtElem envHw0 wg_18.depth tv kv nv) M0 .e4m3fn (t_438) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (t_440) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (t_441) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_19.depth tv kv nv) (envAtElem envHw0 wg_19.depth tv kv nv) M0 .e4m3fn (t_442) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_41_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_41.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_208) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_208) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_41.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_41.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) := hsh0.envAtIndices fd_41.depth tv kv fd_41.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .e4m3fn (t_207) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .e4m3fn (t_207) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_18 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_571).1 (se_571).2 (wg_gemm_18_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_208) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_208) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_41_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_41.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_210) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_210) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_41.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_41.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) := hsh0.envAtIndices fd_41.depth tv kv fd_41.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .e4m3fn (t_209) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .e4m3fn (t_209) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_19 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_578).1 (se_578).2 (wg_gemm_19_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_210) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_41.depth tv kv fd_41.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_41.depth tv kv fd_41.indices isv) v) M0 .fp32 (t_210) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (t_444) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (t_445) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_20.depth tv kv nv) (envAtElem envHw0 wg_20.depth tv kv nv) M0 .e4m3fn (t_446) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (t_448) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (t_449) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_21.depth tv kv nv) (envAtElem envHw0 wg_21.depth tv kv nv) M0 .e4m3fn (t_450) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_42_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_42.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_212) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_212) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_42.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_42.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) := hsh0.envAtIndices fd_42.depth tv kv fd_42.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .e4m3fn (t_211) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .e4m3fn (t_211) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_20 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_583).1 (se_583).2 (wg_gemm_20_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_212) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_212) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_42_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_42.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_214) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_214) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_42.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_42.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) := hsh0.envAtIndices fd_42.depth tv kv fd_42.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .e4m3fn (t_213) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .e4m3fn (t_213) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_21 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_590).1 (se_590).2 (wg_gemm_21_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_214) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_42.depth tv kv fd_42.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_42.depth tv kv fd_42.indices isv) v) M0 .fp32 (t_214) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (t_452) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (t_453) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_22.depth tv kv nv) (envAtElem envHw0 wg_22.depth tv kv nv) M0 .e4m3fn (t_454) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (t_456) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (t_457) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_23.depth tv kv nv) (envAtElem envHw0 wg_23.depth tv kv nv) M0 .e4m3fn (t_458) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_43_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_43.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_216) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_216) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_43.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_43.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) := hsh0.envAtIndices fd_43.depth tv kv fd_43.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .e4m3fn (t_215) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .e4m3fn (t_215) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_22 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_595).1 (se_595).2 (wg_gemm_22_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_216) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_216) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_43_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_43.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_218) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_218) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_43.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_43.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) := hsh0.envAtIndices fd_43.depth tv kv fd_43.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .e4m3fn (t_217) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .e4m3fn (t_217) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_23 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_602).1 (se_602).2 (wg_gemm_23_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_218) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_43.depth tv kv fd_43.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_43.depth tv kv fd_43.indices isv) v) M0 .fp32 (t_218) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fam_gemm_44_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_44.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 .fp32 fd_44.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 .fp32 fd_44.body := by
  have hreads : summary.ReadsWithinList fd_44.reads (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 := hdreads.2.1 _ fd_mem_44 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_44.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_44.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) := hsh0.envAtIndices fd_44.depth tv kv fd_44.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 .fp32 (t_220) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 .fp32 (t_221) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_44.depth tv kv fd_44.indices isv) (envAtIndices envHw0 fd_44.depth tv kv fd_44.indices isv) M0 .fp32 (t_222) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_45_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_45.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 .fp32 fd_45.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 .fp32 fd_45.body := by
  have hreads : summary.ReadsWithinList fd_45.reads (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 := hdreads.2.1 _ fd_mem_45 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_45.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_45.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) := hsh0.envAtIndices fd_45.depth tv kv fd_45.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 .fp32 (t_224) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 .fp32 (t_225) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_45.depth tv kv fd_45.indices isv) (envAtIndices envHw0 fd_45.depth tv kv fd_45.indices isv) M0 .fp32 (t_226) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_46_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_46.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 .fp32 fd_46.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 .fp32 fd_46.body := by
  have hreads : summary.ReadsWithinList fd_46.reads (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 := hdreads.2.1 _ fd_mem_46 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_46.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_46.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) := hsh0.envAtIndices fd_46.depth tv kv fd_46.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 .fp32 (t_228) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 .fp32 (t_229) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_46.depth tv kv fd_46.indices isv) (envAtIndices envHw0 fd_46.depth tv kv fd_46.indices isv) M0 .fp32 (t_230) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_47_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_47.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 .fp32 fd_47.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 .fp32 fd_47.body := by
  have hreads : summary.ReadsWithinList fd_47.reads (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 := hdreads.2.1 _ fd_mem_47 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_47.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_47.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) := hsh0.envAtIndices fd_47.depth tv kv fd_47.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 .fp32 (t_232) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 .fp32 (t_233) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_47.depth tv kv fd_47.indices isv) (envAtIndices envHw0 fd_47.depth tv kv fd_47.indices isv) M0 .fp32 (t_234) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_48_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_48.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 .fp32 fd_48.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 .fp32 fd_48.body := by
  have hreads : summary.ReadsWithinList fd_48.reads (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 := hdreads.2.1 _ fd_mem_48 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_48.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_48.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) := hsh0.envAtIndices fd_48.depth tv kv fd_48.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 .fp32 (t_236) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 .fp32 (t_237) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_48.depth tv kv fd_48.indices isv) (envAtIndices envHw0 fd_48.depth tv kv fd_48.indices isv) M0 .fp32 (t_238) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_49_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_49.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 .fp32 fd_49.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 .fp32 fd_49.body := by
  have hreads : summary.ReadsWithinList fd_49.reads (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 := hdreads.2.1 _ fd_mem_49 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_49.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_49.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) := hsh0.envAtIndices fd_49.depth tv kv fd_49.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 .fp32 (t_240) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 .fp32 (t_241) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_49.depth tv kv fd_49.indices isv) (envAtIndices envHw0 fd_49.depth tv kv fd_49.indices isv) M0 .fp32 (t_242) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_50_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_50.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 .fp32 fd_50.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 .fp32 fd_50.body := by
  have hreads : summary.ReadsWithinList fd_50.reads (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 := hdreads.2.1 _ fd_mem_50 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_50.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_50.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) := hsh0.envAtIndices fd_50.depth tv kv fd_50.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 .fp32 (t_244) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 .fp32 (t_245) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_50.depth tv kv fd_50.indices isv) (envAtIndices envHw0 fd_50.depth tv kv fd_50.indices isv) M0 .fp32 (t_246) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_51_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_51.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 .fp32 fd_51.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 .fp32 fd_51.body := by
  have hreads : summary.ReadsWithinList fd_51.reads (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 := hdreads.2.1 _ fd_mem_51 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_51.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_51.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) := hsh0.envAtIndices fd_51.depth tv kv fd_51.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 .fp32 (t_248) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 .fp32 (t_249) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_51.depth tv kv fd_51.indices isv) (envAtIndices envHw0 fd_51.depth tv kv fd_51.indices isv) M0 .fp32 (t_250) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_6.depth tv kv) (envAt envHw0 rd_6.depth tv kv) M0 .fp32 (t_25) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_266 ck_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (t_460) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (t_461) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_24.depth tv kv nv) (envAtElem envHw0 wg_24.depth tv kv nv) M0 .e4m3fn (t_462) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (t_464) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (t_465) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_25.depth tv kv nv) (envAtElem envHw0 wg_25.depth tv kv nv) M0 .e4m3fn (t_466) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_60_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_60.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_284) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_284) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_60.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_60.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) := hsh0.envAtIndices fd_60.depth tv kv fd_60.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .e4m3fn (t_283) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .e4m3fn (t_283) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_24 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_551).1 (se_551).2 (wg_gemm_24_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_284) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_284) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_60_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_60.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_286) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_286) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_60.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_60.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) := hsh0.envAtIndices fd_60.depth tv kv fd_60.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .e4m3fn (t_285) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .e4m3fn (t_285) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_25 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_561).1 (se_561).2 (wg_gemm_25_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_286) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_60.depth tv kv fd_60.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_60.depth tv kv fd_60.indices isv) v) M0 .fp32 (t_286) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (t_468) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (t_469) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_26.depth tv kv nv) (envAtElem envHw0 wg_26.depth tv kv nv) M0 .e4m3fn (t_470) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (t_472) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (t_473) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_27.depth tv kv nv) (envAtElem envHw0 wg_27.depth tv kv nv) M0 .e4m3fn (t_474) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_61_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_61.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_288) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_288) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_61.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_61.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) := hsh0.envAtIndices fd_61.depth tv kv fd_61.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .e4m3fn (t_287) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .e4m3fn (t_287) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_26 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_571).1 (se_571).2 (wg_gemm_26_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_288) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_288) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_61_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_61.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_290) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_290) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_61.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_61.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) := hsh0.envAtIndices fd_61.depth tv kv fd_61.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .e4m3fn (t_289) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .e4m3fn (t_289) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_27 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_578).1 (se_578).2 (wg_gemm_27_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_290) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_61.depth tv kv fd_61.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_61.depth tv kv fd_61.indices isv) v) M0 .fp32 (t_290) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (t_476) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (t_477) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_28.depth tv kv nv) (envAtElem envHw0 wg_28.depth tv kv nv) M0 .e4m3fn (t_478) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (t_480) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (t_481) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_29.depth tv kv nv) (envAtElem envHw0 wg_29.depth tv kv nv) M0 .e4m3fn (t_482) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_62_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_62.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_292) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_292) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_62.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_62.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) := hsh0.envAtIndices fd_62.depth tv kv fd_62.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .e4m3fn (t_291) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .e4m3fn (t_291) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_28 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_583).1 (se_583).2 (wg_gemm_28_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_292) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_292) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_62_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_62.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_294) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_294) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_62.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_62.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) := hsh0.envAtIndices fd_62.depth tv kv fd_62.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .e4m3fn (t_293) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .e4m3fn (t_293) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_29 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_590).1 (se_590).2 (wg_gemm_29_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_294) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_62.depth tv kv fd_62.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_62.depth tv kv fd_62.indices isv) v) M0 .fp32 (t_294) := rule_shift_decodeFloat_dyMag hdm_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (t_484) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 6) (Int.ofNat 6))) (hi := (Dy.mk (Int.ofNat 7) (Int.ofNat 6))) (ρ := ({ lo := (-448 : ℚ), hi := (448 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_7
  have hsh_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (t_485) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_2 unspecified (envAtElem envS0 wg_30.depth tv kv nv) (envAtElem envHw0 wg_30.depth tv kv nv) M0 .e4m3fn (t_486) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (t_488) := rule_shift_readLeaf (F := .e4m3fn) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag_fp8 (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (t_489) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtElem envS0 wg_31.depth tv kv nv) (envAtElem envHw0 wg_31.depth tv kv nv) M0 .e4m3fn (t_490) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fdot_x_63_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_63.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_296) ∧
    ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_296) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_63.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_63.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) := hsh0.envAtIndices fd_63.depth tv kv fd_63.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .e4m3fn (t_295) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .e4m3fn (t_295) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_30 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_595).1 (se_595).2 (wg_gemm_30_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_296) ∧ ShiftMagHolds summary.shiftSites m_2 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_296) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fdot_y_63_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_63.indices.length) (j : ℤ) (_hlo : (Int.ofNat 0) ≤ j) (_hhi : j < (Int.ofNat 32)) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_298) ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_298) := by
  have hagS0 : EnvGlobalAgree envS0 (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_63.depth tv kv (by decide) isv
  have hagH0 : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_63.depth tv kv (by decide) isv
  have hshBase : EnvShiftAgree (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) := hsh0.envAtIndices fd_63.depth tv kv fd_63.indices isv
  have hsh : EnvShiftAgree (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) := EnvShiftAgree.setBound hshBase 0 j
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := his; have _ := hagS0; have _ := hagH0; have _ := hshBase; have _ := hsh
  have hdm_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .e4m3fn (t_297) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .e4m3fn (t_297) := rule_shift_wgCall_inBound hruns hshRuns hagS0 hagH0 hshBase 0 j wg_mem_31 ((seV rfl)).1 ((seV rfl)).2 ((seV rfl)).1 ((seV rfl)).2 (se_602).1 (se_602).2 (wg_gemm_31_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)
  have hdm_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_298) ∧ ShiftMagHolds summary.shiftSites m_3 unspecified (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envS0 fd_63.depth tv kv fd_63.indices isv) v) (fun v => if v == .bound 0 then some (.int j) else (envAtIndices envHw0 fd_63.depth tv kv fd_63.indices isv) v) M0 .fp32 (t_298) := rule_shift_decodeFloat_dyMag hdm_0
  exact hdm_1

private theorem fam_gemm_64_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_64.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 .fp32 fd_64.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 .fp32 fd_64.body := by
  have hreads : summary.ReadsWithinList fd_64.reads (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 := hdreads.2.1 _ fd_mem_64 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_64.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_64.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) := hsh0.envAtIndices fd_64.depth tv kv fd_64.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 .fp32 (t_300) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 .fp32 (t_301) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_64.depth tv kv fd_64.indices isv) (envAtIndices envHw0 fd_64.depth tv kv fd_64.indices isv) M0 .fp32 (t_302) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_65_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_65.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 .fp32 fd_65.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 .fp32 fd_65.body := by
  have hreads : summary.ReadsWithinList fd_65.reads (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 := hdreads.2.1 _ fd_mem_65 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_65.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_65.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) := hsh0.envAtIndices fd_65.depth tv kv fd_65.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 .fp32 (t_304) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 .fp32 (t_305) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_65.depth tv kv fd_65.indices isv) (envAtIndices envHw0 fd_65.depth tv kv fd_65.indices isv) M0 .fp32 (t_306) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_66_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_66.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 .fp32 fd_66.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 .fp32 fd_66.body := by
  have hreads : summary.ReadsWithinList fd_66.reads (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 := hdreads.2.1 _ fd_mem_66 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_66.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_66.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) := hsh0.envAtIndices fd_66.depth tv kv fd_66.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 .fp32 (t_308) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 .fp32 (t_309) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_66.depth tv kv fd_66.indices isv) (envAtIndices envHw0 fd_66.depth tv kv fd_66.indices isv) M0 .fp32 (t_310) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_67_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_67.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 .fp32 fd_67.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 .fp32 fd_67.body := by
  have hreads : summary.ReadsWithinList fd_67.reads (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 := hdreads.2.1 _ fd_mem_67 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_67.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_67.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) := hsh0.envAtIndices fd_67.depth tv kv fd_67.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 .fp32 (t_312) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 .fp32 (t_313) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_67.depth tv kv fd_67.indices isv) (envAtIndices envHw0 fd_67.depth tv kv fd_67.indices isv) M0 .fp32 (t_314) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_68_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_68.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 .fp32 fd_68.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 .fp32 fd_68.body := by
  have hreads : summary.ReadsWithinList fd_68.reads (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 := hdreads.2.1 _ fd_mem_68 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_68.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_68.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) := hsh0.envAtIndices fd_68.depth tv kv fd_68.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 .fp32 (t_316) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 .fp32 (t_317) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_68.depth tv kv fd_68.indices isv) (envAtIndices envHw0 fd_68.depth tv kv fd_68.indices isv) M0 .fp32 (t_318) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_69_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_69.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 .fp32 fd_69.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 .fp32 fd_69.body := by
  have hreads : summary.ReadsWithinList fd_69.reads (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 := hdreads.2.1 _ fd_mem_69 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_69.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_69.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) := hsh0.envAtIndices fd_69.depth tv kv fd_69.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 .fp32 (t_320) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 .fp32 (t_321) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_69.depth tv kv fd_69.indices isv) (envAtIndices envHw0 fd_69.depth tv kv fd_69.indices isv) M0 .fp32 (t_322) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_70_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_70.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 .fp32 fd_70.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 .fp32 fd_70.body := by
  have hreads : summary.ReadsWithinList fd_70.reads (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 := hdreads.2.1 _ fd_mem_70 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_70.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_70.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) := hsh0.envAtIndices fd_70.depth tv kv fd_70.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 .fp32 (t_324) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 .fp32 (t_325) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_70.depth tv kv fd_70.indices isv) (envAtIndices envHw0 fd_70.depth tv kv fd_70.indices isv) M0 .fp32 (t_326) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_71_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_71.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 .fp32 fd_71.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 .fp32 fd_71.body := by
  have hreads : summary.ReadsWithinList fd_71.reads (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 := hdreads.2.1 _ fd_mem_71 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_71.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_71.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) := hsh0.envAtIndices fd_71.depth tv kv fd_71.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 .fp32 (t_328) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 .fp32 (t_329) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_71.depth tv kv fd_71.indices isv) (envAtIndices envHw0 fd_71.depth tv kv fd_71.indices isv) M0 .fp32 (t_330) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_1.depth tv kv) (envAt envHw0 rd_1.depth tv kv) M0 .fp32 (t_5) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_357 ck_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_3.depth tv kv) (envAt envHw0 rd_3.depth tv kv) M0 .fp32 (t_13) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_362 ck_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_5.depth tv kv) (envAt envHw0 rd_5.depth tv kv) M0 .fp32 (t_21) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_367 ck_0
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
  have hsh_0 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (t_29) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.ofNat 0) (Int.ofNat 0))) (hi := (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56))) (ρ := ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl se_372 ck_0
  have hsh_1 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (t_30) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_0 unspecified (envAt envS0 rd_7.depth tv kv) (envAt envHw0 rd_7.depth tv kv) M0 .fp32 (t_31) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_1 hsh_4⟩

private theorem fam_gemm_12_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_12.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 .fp32 fd_12.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 .fp32 fd_12.body := by
  have hreads : summary.ReadsWithinList fd_12.reads (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 := hdreads.2.1 _ fd_mem_12 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_12.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_12.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) := hsh0.envAtIndices fd_12.depth tv kv fd_12.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 .fp32 (t_92) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 .fp32 (t_93) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_12.depth tv kv fd_12.indices isv) (envAtIndices envHw0 fd_12.depth tv kv fd_12.indices isv) M0 .fp32 (t_94) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_13_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_13.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 .fp32 fd_13.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 .fp32 fd_13.body := by
  have hreads : summary.ReadsWithinList fd_13.reads (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 := hdreads.2.1 _ fd_mem_13 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_13.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_13.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) := hsh0.envAtIndices fd_13.depth tv kv fd_13.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 .fp32 (t_96) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 .fp32 (t_97) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_13.depth tv kv fd_13.indices isv) (envAtIndices envHw0 fd_13.depth tv kv fd_13.indices isv) M0 .fp32 (t_98) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_14_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_14.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 .fp32 fd_14.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 .fp32 fd_14.body := by
  have hreads : summary.ReadsWithinList fd_14.reads (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 := hdreads.2.1 _ fd_mem_14 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_14.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_14.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) := hsh0.envAtIndices fd_14.depth tv kv fd_14.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 .fp32 (t_100) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 .fp32 (t_101) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_14.depth tv kv fd_14.indices isv) (envAtIndices envHw0 fd_14.depth tv kv fd_14.indices isv) M0 .fp32 (t_102) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_15_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_15.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 .fp32 fd_15.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 .fp32 fd_15.body := by
  have hreads : summary.ReadsWithinList fd_15.reads (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 := hdreads.2.1 _ fd_mem_15 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_15.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_15.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) := hsh0.envAtIndices fd_15.depth tv kv fd_15.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 .fp32 (t_104) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 .fp32 (t_105) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_15.depth tv kv fd_15.indices isv) (envAtIndices envHw0 fd_15.depth tv kv fd_15.indices isv) M0 .fp32 (t_106) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_16_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_16.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 .fp32 fd_16.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 .fp32 fd_16.body := by
  have hreads : summary.ReadsWithinList fd_16.reads (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 := hdreads.2.1 _ fd_mem_16 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_16.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_16.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) := hsh0.envAtIndices fd_16.depth tv kv fd_16.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 .fp32 (t_108) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 .fp32 (t_109) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_16.depth tv kv fd_16.indices isv) (envAtIndices envHw0 fd_16.depth tv kv fd_16.indices isv) M0 .fp32 (t_110) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_17_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_17.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 .fp32 fd_17.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 .fp32 fd_17.body := by
  have hreads : summary.ReadsWithinList fd_17.reads (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 := hdreads.2.1 _ fd_mem_17 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_17.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_17.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) := hsh0.envAtIndices fd_17.depth tv kv fd_17.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 .fp32 (t_112) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 .fp32 (t_113) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_17.depth tv kv fd_17.indices isv) (envAtIndices envHw0 fd_17.depth tv kv fd_17.indices isv) M0 .fp32 (t_114) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_18_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_18.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 .fp32 fd_18.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 .fp32 fd_18.body := by
  have hreads : summary.ReadsWithinList fd_18.reads (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 := hdreads.2.1 _ fd_mem_18 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_18.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_18.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) := hsh0.envAtIndices fd_18.depth tv kv fd_18.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 .fp32 (t_116) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 .fp32 (t_117) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_18.depth tv kv fd_18.indices isv) (envAtIndices envHw0 fd_18.depth tv kv fd_18.indices isv) M0 .fp32 (t_118) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_19_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_19.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 .fp32 fd_19.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 .fp32 fd_19.body := by
  have hreads : summary.ReadsWithinList fd_19.reads (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 := hdreads.2.1 _ fd_mem_19 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_19.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_19.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) := hsh0.envAtIndices fd_19.depth tv kv fd_19.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 .fp32 (t_120) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 .fp32 (t_121) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_19.depth tv kv fd_19.indices isv) (envAtIndices envHw0 fd_19.depth tv kv fd_19.indices isv) M0 .fp32 (t_122) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_32_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_32.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 .fp32 fd_32.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 .fp32 fd_32.body := by
  have hreads : summary.ReadsWithinList fd_32.reads (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 := hdreads.2.1 _ fd_mem_32 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_32.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_32.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) := hsh0.envAtIndices fd_32.depth tv kv fd_32.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 .fp32 (t_172) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 .fp32 (t_173) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_32.depth tv kv fd_32.indices isv) (envAtIndices envHw0 fd_32.depth tv kv fd_32.indices isv) M0 .fp32 (t_174) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_33_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_33.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 .fp32 fd_33.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 .fp32 fd_33.body := by
  have hreads : summary.ReadsWithinList fd_33.reads (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 := hdreads.2.1 _ fd_mem_33 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_33.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_33.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) := hsh0.envAtIndices fd_33.depth tv kv fd_33.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 .fp32 (t_176) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 .fp32 (t_177) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_33.depth tv kv fd_33.indices isv) (envAtIndices envHw0 fd_33.depth tv kv fd_33.indices isv) M0 .fp32 (t_178) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_34_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_34.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 .fp32 fd_34.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 .fp32 fd_34.body := by
  have hreads : summary.ReadsWithinList fd_34.reads (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 := hdreads.2.1 _ fd_mem_34 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_34.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_34.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) := hsh0.envAtIndices fd_34.depth tv kv fd_34.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 .fp32 (t_180) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 .fp32 (t_181) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_34.depth tv kv fd_34.indices isv) (envAtIndices envHw0 fd_34.depth tv kv fd_34.indices isv) M0 .fp32 (t_182) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_35_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_35.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 .fp32 fd_35.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 .fp32 fd_35.body := by
  have hreads : summary.ReadsWithinList fd_35.reads (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 := hdreads.2.1 _ fd_mem_35 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_35.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_35.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) := hsh0.envAtIndices fd_35.depth tv kv fd_35.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 .fp32 (t_184) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 .fp32 (t_185) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_35.depth tv kv fd_35.indices isv) (envAtIndices envHw0 fd_35.depth tv kv fd_35.indices isv) M0 .fp32 (t_186) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_36_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_36.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 .fp32 fd_36.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 .fp32 fd_36.body := by
  have hreads : summary.ReadsWithinList fd_36.reads (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 := hdreads.2.1 _ fd_mem_36 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_36.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_36.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) := hsh0.envAtIndices fd_36.depth tv kv fd_36.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 .fp32 (t_188) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 .fp32 (t_189) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_36.depth tv kv fd_36.indices isv) (envAtIndices envHw0 fd_36.depth tv kv fd_36.indices isv) M0 .fp32 (t_190) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_37_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_37.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 .fp32 fd_37.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 .fp32 fd_37.body := by
  have hreads : summary.ReadsWithinList fd_37.reads (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 := hdreads.2.1 _ fd_mem_37 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_37.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_37.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) := hsh0.envAtIndices fd_37.depth tv kv fd_37.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 .fp32 (t_192) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 .fp32 (t_193) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_37.depth tv kv fd_37.indices isv) (envAtIndices envHw0 fd_37.depth tv kv fd_37.indices isv) M0 .fp32 (t_194) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_38_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_38.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 .fp32 fd_38.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 .fp32 fd_38.body := by
  have hreads : summary.ReadsWithinList fd_38.reads (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 := hdreads.2.1 _ fd_mem_38 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_38.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_38.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) := hsh0.envAtIndices fd_38.depth tv kv fd_38.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 .fp32 (t_196) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 .fp32 (t_197) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_38.depth tv kv fd_38.indices isv) (envAtIndices envHw0 fd_38.depth tv kv fd_38.indices isv) M0 .fp32 (t_198) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_39_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_39.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 .fp32 fd_39.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 .fp32 fd_39.body := by
  have hreads : summary.ReadsWithinList fd_39.reads (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 := hdreads.2.1 _ fd_mem_39 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_39.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_39.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) := hsh0.envAtIndices fd_39.depth tv kv fd_39.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 .fp32 (t_200) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 .fp32 (t_201) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_39.depth tv kv fd_39.indices isv) (envAtIndices envHw0 fd_39.depth tv kv fd_39.indices isv) M0 .fp32 (t_202) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_52_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_52.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 .fp32 fd_52.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 .fp32 fd_52.body := by
  have hreads : summary.ReadsWithinList fd_52.reads (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 := hdreads.2.1 _ fd_mem_52 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_52.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_52.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) := hsh0.envAtIndices fd_52.depth tv kv fd_52.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 .fp32 (t_252) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 .fp32 (t_253) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_52.depth tv kv fd_52.indices isv) (envAtIndices envHw0 fd_52.depth tv kv fd_52.indices isv) M0 .fp32 (t_254) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_53_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_53.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 .fp32 fd_53.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 .fp32 fd_53.body := by
  have hreads : summary.ReadsWithinList fd_53.reads (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 := hdreads.2.1 _ fd_mem_53 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_53.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_53.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) := hsh0.envAtIndices fd_53.depth tv kv fd_53.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 .fp32 (t_256) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 .fp32 (t_257) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_53.depth tv kv fd_53.indices isv) (envAtIndices envHw0 fd_53.depth tv kv fd_53.indices isv) M0 .fp32 (t_258) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_54_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_54.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 .fp32 fd_54.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 .fp32 fd_54.body := by
  have hreads : summary.ReadsWithinList fd_54.reads (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 := hdreads.2.1 _ fd_mem_54 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_54.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_54.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) := hsh0.envAtIndices fd_54.depth tv kv fd_54.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 .fp32 (t_260) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 .fp32 (t_261) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_54.depth tv kv fd_54.indices isv) (envAtIndices envHw0 fd_54.depth tv kv fd_54.indices isv) M0 .fp32 (t_262) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_55_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_55.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 .fp32 fd_55.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 .fp32 fd_55.body := by
  have hreads : summary.ReadsWithinList fd_55.reads (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 := hdreads.2.1 _ fd_mem_55 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_55.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_55.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) := hsh0.envAtIndices fd_55.depth tv kv fd_55.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 .fp32 (t_264) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 .fp32 (t_265) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_55.depth tv kv fd_55.indices isv) (envAtIndices envHw0 fd_55.depth tv kv fd_55.indices isv) M0 .fp32 (t_266) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_56_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_56.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 .fp32 fd_56.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 .fp32 fd_56.body := by
  have hreads : summary.ReadsWithinList fd_56.reads (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 := hdreads.2.1 _ fd_mem_56 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_56.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_56.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) := hsh0.envAtIndices fd_56.depth tv kv fd_56.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 .fp32 (t_268) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 .fp32 (t_269) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_56.depth tv kv fd_56.indices isv) (envAtIndices envHw0 fd_56.depth tv kv fd_56.indices isv) M0 .fp32 (t_270) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_57_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_57.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 .fp32 fd_57.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 .fp32 fd_57.body := by
  have hreads : summary.ReadsWithinList fd_57.reads (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 := hdreads.2.1 _ fd_mem_57 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_57.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_57.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) := hsh0.envAtIndices fd_57.depth tv kv fd_57.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 .fp32 (t_272) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 .fp32 (t_273) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_57.depth tv kv fd_57.indices isv) (envAtIndices envHw0 fd_57.depth tv kv fd_57.indices isv) M0 .fp32 (t_274) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_58_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_58.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 .fp32 fd_58.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 .fp32 fd_58.body := by
  have hreads : summary.ReadsWithinList fd_58.reads (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 := hdreads.2.1 _ fd_mem_58 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_58.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_58.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) := hsh0.envAtIndices fd_58.depth tv kv fd_58.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 .fp32 (t_276) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 .fp32 (t_277) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_58.depth tv kv fd_58.indices isv) (envAtIndices envHw0 fd_58.depth tv kv fd_58.indices isv) M0 .fp32 (t_278) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_59_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_59.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 .fp32 fd_59.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 .fp32 fd_59.body := by
  have hreads : summary.ReadsWithinList fd_59.reads (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 := hdreads.2.1 _ fd_mem_59 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_59.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_59.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) := hsh0.envAtIndices fd_59.depth tv kv fd_59.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 .fp32 (t_280) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 .fp32 (t_281) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_59.depth tv kv fd_59.indices isv) (envAtIndices envHw0 fd_59.depth tv kv fd_59.indices isv) M0 .fp32 (t_282) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_72_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_72.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 .fp32 fd_72.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 .fp32 fd_72.body := by
  have hreads : summary.ReadsWithinList fd_72.reads (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 := hdreads.2.1 _ fd_mem_72 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_72.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_72.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) := hsh0.envAtIndices fd_72.depth tv kv fd_72.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 .fp32 (t_332) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 .fp32 (t_333) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_72.depth tv kv fd_72.indices isv) (envAtIndices envHw0 fd_72.depth tv kv fd_72.indices isv) M0 .fp32 (t_334) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_73_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_73.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 .fp32 fd_73.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 .fp32 fd_73.body := by
  have hreads : summary.ReadsWithinList fd_73.reads (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 := hdreads.2.1 _ fd_mem_73 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_73.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_73.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) := hsh0.envAtIndices fd_73.depth tv kv fd_73.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 .fp32 (t_336) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 .fp32 (t_337) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_73.depth tv kv fd_73.indices isv) (envAtIndices envHw0 fd_73.depth tv kv fd_73.indices isv) M0 .fp32 (t_338) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_74_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_74.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 .fp32 fd_74.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 .fp32 fd_74.body := by
  have hreads : summary.ReadsWithinList fd_74.reads (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 := hdreads.2.1 _ fd_mem_74 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_74.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_74.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) := hsh0.envAtIndices fd_74.depth tv kv fd_74.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 .fp32 (t_340) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 .fp32 (t_341) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_74.depth tv kv fd_74.indices isv) (envAtIndices envHw0 fd_74.depth tv kv fd_74.indices isv) M0 .fp32 (t_342) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_75_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_75.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 .fp32 fd_75.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 .fp32 fd_75.body := by
  have hreads : summary.ReadsWithinList fd_75.reads (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 := hdreads.2.1 _ fd_mem_75 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_75.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_75.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) := hsh0.envAtIndices fd_75.depth tv kv fd_75.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 .fp32 (t_344) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 .fp32 (t_345) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_75.depth tv kv fd_75.indices isv) (envAtIndices envHw0 fd_75.depth tv kv fd_75.indices isv) M0 .fp32 (t_346) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_76_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_76.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 .fp32 fd_76.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 .fp32 fd_76.body := by
  have hreads : summary.ReadsWithinList fd_76.reads (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 := hdreads.2.1 _ fd_mem_76 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_76.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_76.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) := hsh0.envAtIndices fd_76.depth tv kv fd_76.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 .fp32 (t_348) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 .fp32 (t_349) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_76.depth tv kv fd_76.indices isv) (envAtIndices envHw0 fd_76.depth tv kv fd_76.indices isv) M0 .fp32 (t_350) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_77_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_77.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 .fp32 fd_77.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 .fp32 fd_77.body := by
  have hreads : summary.ReadsWithinList fd_77.reads (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 := hdreads.2.1 _ fd_mem_77 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_77.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_77.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) := hsh0.envAtIndices fd_77.depth tv kv fd_77.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 .fp32 (t_352) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 .fp32 (t_353) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_77.depth tv kv fd_77.indices isv) (envAtIndices envHw0 fd_77.depth tv kv fd_77.indices isv) M0 .fp32 (t_354) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_78_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_78.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 .fp32 fd_78.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 .fp32 fd_78.body := by
  have hreads : summary.ReadsWithinList fd_78.reads (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 := hdreads.2.1 _ fd_mem_78 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_78.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_78.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) := hsh0.envAtIndices fd_78.depth tv kv fd_78.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 .fp32 (t_356) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 .fp32 (t_357) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_78.depth tv kv fd_78.indices isv) (envAtIndices envHw0 fd_78.depth tv kv fd_78.indices isv) M0 .fp32 (t_358) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private theorem fam_gemm_79_f32_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (tv kv : ℤ) (isv : List ℤ) (his : isv.length = fd_79.indices.length) :
    ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 .fp32 fd_79.body ∧
    ShiftMagHolds summary.shiftSites m_3 unspecified (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 .fp32 fd_79.body := by
  have hreads : summary.ReadsWithinList fd_79.reads (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 := hdreads.2.1 _ fd_mem_79 tv kv isv his
  have hagS : EnvGlobalAgree envS0 (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) := (EnvGlobalAgree.refl envS0).envAtIndices fd_79.depth tv kv (by decide) isv
  have hagH : EnvGlobalAgree envHw0 (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) := (EnvGlobalAgree.refl envHw0).envAtIndices fd_79.depth tv kv (by decide) isv
  have hsh : EnvShiftAgree (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) := hsh0.envAtIndices fd_79.depth tv kv fd_79.indices isv
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hsh0; have _ := hshRuns; have _ := hreads; have _ := hagS; have _ := hagH; have _ := hsh
  have hsh_0 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 .fp32 (t_360) := rule_shift_readLeaf (F := .fp32) (lo := (Dy.mk (Int.negSucc 2) (Int.ofNat 1))) (hi := (Dy.mk (Int.ofNat 3) (Int.ofNat 1))) (ρ := ({ lo := (-6 : ℚ), hi := (6 : ℚ), negInf := false } : InputRange)) hreads hsh (mem_of_idxFast 0 rfl) (mem_of_idxFast 0 rfl) rfl (se1 rfl (se2 rfl (seV rfl) (seV rfl))) ck_16
  have hsh_1 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 .fp32 (SymTerm.const 0) := rule_shift_weaken (by decide) (rule_shift_zero_dyMag (Or.inl rfl)).1
  have hsh_2 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 .fp32 (t_361) := rule_shift_selpSame hsh (seV rfl) hsh_0 hsh_1
  have hsh_3 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 .fp32 (SymTerm.unknown) := rule_shift_opaque ck_4 (by decide)
  have hsh_4 : ShiftDyHolds summary.shiftSites d_3 unspecified (envAtIndices envS0 fd_79.depth tv kv fd_79.indices isv) (envAtIndices envHw0 fd_79.depth tv kv fd_79.indices isv) M0 .fp32 (t_362) := rule_shift_selpSame hsh (seV rfl) hsh_2 hsh_3
  exact ⟨hsh_4, rule_shift_magOfDy ck_18 hsh_4⟩

private def gemmEvalTbl : GemmEvalTable :=
  { dys := [d_0, d_1, d_2, d_3, d_4, d_5, d_6, d_7, d_8, d_9, d_10, d_11, d_12, d_13, d_14, d_15, d_16, d_17, d_18, d_19, d_20],
    mags := [m_0, m_1, m_2, m_3, m_4, m_5, m_6, m_7, m_8, m_9, m_10, m_11, m_12, m_13, m_14, m_15, m_16, m_17, m_18, m_19, m_20],
    zeroDy := 1, zeroMag := 1,
    leafRules := [(1016, .fp32, ({ lo := (0 : ℚ), hi := ({ num := (Int.ofNat 3), den := 224, den_nz := by decide, reduced := by decide } : ℚ), negInf := false } : InputRange), (Dy.mk (Int.ofNat 0) (Int.ofNat 0)), (Dy.mk (Int.ofNat 1930114126015927) (Int.negSucc 56)), 0, 0)],
    rdRules := [(0, 595, 0, .fp32, 0, 0), (1, 595, 0, .fp32, 0, 0), (2, 595, 0, .fp32, 0, 0), (3, 595, 0, .fp32, 0, 0), (0, 598, 0, .fp32, 0, 0), (1, 598, 0, .fp32, 0, 0), (2, 598, 0, .fp32, 0, 0), (3, 598, 0, .fp32, 0, 0)],
    famRules := [(0, 510, 0, 1, .fp32, 3, 3), (0, 504, 0, 1, .fp32, 3, 3), (0, 498, 0, 1, .fp32, 3, 3), (0, 492, 0, 1, .fp32, 3, 3), (0, 486, 0, 1, .fp32, 3, 3), (0, 480, 0, 1, .fp32, 3, 3), (0, 468, 0, 1, .fp32, 3, 3), (0, 474, 0, 1, .fp32, 3, 3), (1, 510, 0, 1, .fp32, 3, 3), (1, 504, 0, 1, .fp32, 3, 3), (1, 498, 0, 1, .fp32, 3, 3), (1, 492, 0, 1, .fp32, 3, 3), (1, 486, 0, 1, .fp32, 3, 3), (1, 480, 0, 1, .fp32, 3, 3), (1, 468, 0, 1, .fp32, 3, 3), (1, 474, 0, 1, .fp32, 3, 3), (2, 510, 0, 1, .fp32, 3, 3), (2, 504, 0, 1, .fp32, 3, 3), (2, 498, 0, 1, .fp32, 3, 3), (2, 492, 0, 1, .fp32, 3, 3), (2, 486, 0, 1, .fp32, 3, 3), (2, 480, 0, 1, .fp32, 3, 3), (2, 468, 0, 1, .fp32, 3, 3), (2, 474, 0, 1, .fp32, 3, 3), (3, 510, 0, 1, .fp32, 3, 3), (3, 504, 0, 1, .fp32, 3, 3), (3, 498, 0, 1, .fp32, 3, 3), (3, 492, 0, 1, .fp32, 3, 3), (3, 486, 0, 1, .fp32, 3, 3), (3, 480, 0, 1, .fp32, 3, 3), (3, 468, 0, 1, .fp32, 3, 3), (3, 474, 0, 1, .fp32, 3, 3), (0, 558, 0, 1, .fp32, 3, 3), (0, 552, 0, 1, .fp32, 3, 3), (0, 546, 0, 1, .fp32, 3, 3), (0, 540, 0, 1, .fp32, 3, 3), (0, 534, 0, 1, .fp32, 3, 3), (0, 528, 0, 1, .fp32, 3, 3), (0, 516, 0, 1, .fp32, 3, 3), (0, 522, 0, 1, .fp32, 3, 3), (1, 558, 0, 1, .fp32, 3, 3), (1, 552, 0, 1, .fp32, 3, 3), (1, 546, 0, 1, .fp32, 3, 3), (1, 540, 0, 1, .fp32, 3, 3), (1, 534, 0, 1, .fp32, 3, 3), (1, 528, 0, 1, .fp32, 3, 3), (1, 516, 0, 1, .fp32, 3, 3), (1, 522, 0, 1, .fp32, 3, 3), (2, 558, 0, 1, .fp32, 3, 3), (2, 552, 0, 1, .fp32, 3, 3), (2, 546, 0, 1, .fp32, 3, 3), (2, 540, 0, 1, .fp32, 3, 3), (2, 534, 0, 1, .fp32, 3, 3), (2, 528, 0, 1, .fp32, 3, 3), (2, 516, 0, 1, .fp32, 3, 3), (2, 522, 0, 1, .fp32, 3, 3), (3, 558, 0, 1, .fp32, 3, 3), (3, 552, 0, 1, .fp32, 3, 3), (3, 546, 0, 1, .fp32, 3, 3), (3, 540, 0, 1, .fp32, 3, 3), (3, 534, 0, 1, .fp32, 3, 3), (3, 528, 0, 1, .fp32, 3, 3), (3, 516, 0, 1, .fp32, 3, 3), (3, 522, 0, 1, .fp32, 3, 3)],
    fdotFp8Rules := [(0, 612, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (0, 624, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (0, 636, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (0, 648, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 612, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 624, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 636, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (1, 648, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 612, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 624, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 636, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (2, 648, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 612, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 624, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 636, 0, 3, .e4m3fn, 32, 2, 3, 2, 3), (3, 648, 0, 3, .e4m3fn, 32, 2, 3, 2, 3)],
    mmaFp8Rules := [(.e4m3fn, 32, 2, 3, 1, 2, 3, 4, 4), (.e4m3fn, 32, 2, 3, 4, 2, 3, 5, 5), (.e4m3fn, 32, 2, 3, 5, 2, 3, 6, 6), (.e4m3fn, 32, 2, 3, 6, 2, 3, 7, 7)],
    fbinRules := [(.fp32, FBin.max, true, 7, 7, 1, 1, 8, 8), (.fp32, FBin.mul, true, 8, 8, 3, 3, 9, 9), (.fp32, FBin.add, true, 16, 16, 16, 16, 17, 17), (.fp32, FBin.mul, true, 0, 0, 17, 17, 18, 18), (.fp32, FBin.add, true, 18, 18, 18, 18, 19, 19), (.fp32, FBin.add, true, 19, 19, 19, 19, 20, 20)],
    ffmaRules := [(.fp32, true, 8, 8, 3, 3, 9, 9, 10, 10), (.fp32, true, 8, 8, 3, 3, 10, 10, 11, 11), (.fp32, true, 8, 8, 3, 3, 11, 11, 12, 12), (.fp32, true, 8, 8, 3, 3, 12, 12, 13, 13), (.fp32, true, 8, 8, 3, 3, 13, 13, 14, 14), (.fp32, true, 8, 8, 3, 3, 14, 14, 15, 15), (.fp32, true, 8, 8, 3, 3, 15, 15, 16, 16)],
    selpRules := [(0, 0, 1, 1, 0, 0), (18, 18, 18, 18, 18, 18), (19, 19, 19, 19, 19, 19)],
    cvtRules := [] }

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
private theorem gemmEvalTbl_rulesValid : gemmEvalTbl.rulesValid = true := by decide

private theorem gemmEvalTbl_leafOk : GemmEvalLeafOk summary gemmEvalTbl := (listAll_cons rfl listAll_nil)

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
    GemmEvalFamOk summary gemmEvalTbl unspecified envS envHw M0 := (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_4 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_4_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_4 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_4_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_5 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_5_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_5 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_5_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_6 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_6_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_6 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_6_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_7 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_7_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_7 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_7_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_8 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_8_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_8 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_8_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_9 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_9_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_9 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_9_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_10 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_10_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_10 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_10_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_11 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_11_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_11 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_11_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_24 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_24_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_24 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_24_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_25 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_25_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_25 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_25_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_26 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_26_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_26 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_26_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_27 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_27_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_27 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_27_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_28 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_28_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_28 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_28_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_29 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_29_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_29 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_29_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_30 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_30_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_30 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_30_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_31 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_31_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_31 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_31_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_44 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_44_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_44 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_44_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_45 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_45_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_45 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_45_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_46 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_46_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_46 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_46_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_47 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_47_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_47 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_47_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_48 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_48_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_48 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_48_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_49 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_49_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_49 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_49_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_50 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_50_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_50 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_50_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_51 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_51_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_51 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_51_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_64 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_64_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_64 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_64_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_65 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_65_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_65 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_65_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_66 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_66_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_66 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_66_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_67 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_67_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_67 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_67_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_68 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_68_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_68 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_68_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_69 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_69_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_69 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_69_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_70 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_70_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_70 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_70_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_71 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_71_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_71 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_71_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_12 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_12_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_12 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_12_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_13 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_13_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_13 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_13_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_14 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_14_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_14 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_14_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_15 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_15_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_15 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_15_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_16 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_16_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_16 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_16_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_17 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_17_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_17 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_17_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_18 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_18_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_18 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_18_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_19 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_19_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_19 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_19_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_32 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_32_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_32 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_32_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_33 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_33_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_33 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_33_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_34 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_34_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_34 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_34_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_35 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_35_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_35 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_35_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_36 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_36_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_36 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_36_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_37 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_37_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_37 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_37_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_38 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_38_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_38 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_38_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_39 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_39_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_39 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_39_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_52 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_52_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_52 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_52_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_53 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_53_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_53 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_53_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_54 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_54_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_54 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_54_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_55 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_55_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_55 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_55_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_56 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_56_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_56 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_56_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_57 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_57_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_57 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_57_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_58 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_58_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_58 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_58_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_59 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_59_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_59 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_59_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_72 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_72_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_72 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_72_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_73 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_73_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_73 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_73_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_74 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_74_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_74 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_74_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_75 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_75_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_75 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_75_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_76 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_76_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_76 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_76_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_77 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_77_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_77 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_77_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_78 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_78_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_78 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_78_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => ⟨rule_shift_familyCall hruns hshRuns hagS hagH hsh fd_mem_79 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_79_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).1), rule_shift_magFamilyCall hruns hshRuns hagS hagH hsh fd_mem_79 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen (fun tv kv isv his => (fam_gemm_79_f32_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns tv kv isv his).2)⟩) listAll_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option linter.unusedVariables false in
private theorem gemmEvalTbl_dotOk {unspecified : Unspecified ℝ} {envS0 envHw0 envS envHw : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0)
    (hagS : EnvGlobalAgree envS0 envS) (hagH : EnvGlobalAgree envHw0 envHw) (hsh : EnvShiftAgree envS envHw) :
    GemmEvalDotFp8Ok summary gemmEvalTbl unspecified envS envHw M0 := (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_0 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_21 (fdot_x_0_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_0_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_1 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_30 (fdot_x_1_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_1_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_2 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_36 (fdot_x_2_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_2_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_3 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_42 (fdot_x_3_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_3_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_20 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_124 (fdot_x_20_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_20_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_21 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_125 (fdot_x_21_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_21_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_22 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_126 (fdot_x_22_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_22_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_23 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_127 (fdot_x_23_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_23_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_40 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_128 (fdot_x_40_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_40_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_41 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_129 (fdot_x_41_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_41_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_42 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_130 (fdot_x_42_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_42_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_43 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_131 (fdot_x_43_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_43_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_60 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_132 (fdot_x_60_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_60_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_61 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_133 (fdot_x_61_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_61_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_62 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_134 (fdot_x_62_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_62_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) (listAll_cons (fun _ _ _ htNoR htNe hkNoR hkNe hiNoR hiNe hiLen => rule_shift_familyDot_reduceMsum_dyMag_fp8 hparams hruns hshRuns hagS hagH hsh fd_mem_63 htNoR htNe hkNoR hkNe hiNoR hiNe hiLen ck_135 (fdot_x_63_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns) (fdot_y_63_holds hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns)) listAll_nil))))))))))))))))

private theorem ev_0_118 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_636) = some (18, 18) := by decide
private theorem ev_0_233 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_753) = some (18, 18) := by decide
private theorem ev_0_348 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_868) = some (18, 18) := by decide
private theorem ev_0_463 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_983) = some (18, 18) := by decide
private theorem ev_0_578 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1098) = some (18, 18) := by decide
private theorem ev_0_696 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1217) = some (18, 18) := by decide
private theorem ev_0_810 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1332) = some (18, 18) := by decide
private theorem ev_0_924 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1446) = some (18, 18) := by decide
private theorem ev_0_1038 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1560) = some (18, 18) := by decide
private theorem ev_0_1152 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1674) = some (18, 18) := by decide
private theorem ev_0_1270 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1792) = some (18, 18) := by decide
private theorem ev_0_1385 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_1907) = some (18, 18) := by decide
private theorem ev_0_1500 : evalGemmTerm gemmEvalTbl w_0.ptxReads .fp32 (t_2022) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_636) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_636) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_868) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_868) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_983) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_983) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1102) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1102) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_0_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_2027) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_2027) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_2027) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_1_118 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2157) = some (18, 18) := by decide
private theorem ev_1_233 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2256) = some (18, 18) := by decide
private theorem ev_1_348 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2355) = some (18, 18) := by decide
private theorem ev_1_463 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2454) = some (18, 18) := by decide
private theorem ev_1_578 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2553) = some (18, 18) := by decide
private theorem ev_1_696 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2655) = some (18, 18) := by decide
private theorem ev_1_810 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2753) = some (18, 18) := by decide
private theorem ev_1_924 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2851) = some (18, 18) := by decide
private theorem ev_1_1038 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_2949) = some (18, 18) := by decide
private theorem ev_1_1152 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_3047) = some (18, 18) := by decide
private theorem ev_1_1270 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_3149) = some (18, 18) := by decide
private theorem ev_1_1385 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_3248) = some (18, 18) := by decide
private theorem ev_1_1500 : evalGemmTerm gemmEvalTbl w_1.ptxReads .fp32 (t_3347) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2157) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2157) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2557) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2557) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_1_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_3352) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_3352) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_3352) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_2_118 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3498) = some (18, 18) := by decide
private theorem ev_2_233 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3612) = some (18, 18) := by decide
private theorem ev_2_348 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3726) = some (18, 18) := by decide
private theorem ev_2_463 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3840) = some (18, 18) := by decide
private theorem ev_2_578 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_3954) = some (18, 18) := by decide
private theorem ev_2_696 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4072) = some (18, 18) := by decide
private theorem ev_2_810 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4186) = some (18, 18) := by decide
private theorem ev_2_924 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4300) = some (18, 18) := by decide
private theorem ev_2_1038 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4414) = some (18, 18) := by decide
private theorem ev_2_1152 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4528) = some (18, 18) := by decide
private theorem ev_2_1270 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4646) = some (18, 18) := by decide
private theorem ev_2_1385 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4761) = some (18, 18) := by decide
private theorem ev_2_1500 : evalGemmTerm gemmEvalTbl w_2.ptxReads .fp32 (t_4876) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3498) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3498) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3958) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3958) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_2_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_4881) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_4881) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_4881) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_3_118 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5003) = some (18, 18) := by decide
private theorem ev_3_233 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5101) = some (18, 18) := by decide
private theorem ev_3_348 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5199) = some (18, 18) := by decide
private theorem ev_3_463 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5297) = some (18, 18) := by decide
private theorem ev_3_578 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5395) = some (18, 18) := by decide
private theorem ev_3_696 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5497) = some (18, 18) := by decide
private theorem ev_3_810 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5595) = some (18, 18) := by decide
private theorem ev_3_924 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5693) = some (18, 18) := by decide
private theorem ev_3_1038 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5791) = some (18, 18) := by decide
private theorem ev_3_1152 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5889) = some (18, 18) := by decide
private theorem ev_3_1270 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_5991) = some (18, 18) := by decide
private theorem ev_3_1385 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_6090) = some (18, 18) := by decide
private theorem ev_3_1500 : evalGemmTerm gemmEvalTbl w_3.ptxReads .fp32 (t_6189) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5003) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5003) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5399) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5399) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_3_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6194) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6194) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6194) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_4_118 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_6308) = some (18, 18) := by decide
private theorem ev_4_233 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_753) = some (18, 18) := by decide
private theorem ev_4_348 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_868) = some (18, 18) := by decide
private theorem ev_4_463 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_983) = some (18, 18) := by decide
private theorem ev_4_578 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1098) = some (18, 18) := by decide
private theorem ev_4_696 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1217) = some (18, 18) := by decide
private theorem ev_4_810 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1332) = some (18, 18) := by decide
private theorem ev_4_924 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1446) = some (18, 18) := by decide
private theorem ev_4_1038 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1560) = some (18, 18) := by decide
private theorem ev_4_1152 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1674) = some (18, 18) := by decide
private theorem ev_4_1270 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1792) = some (18, 18) := by decide
private theorem ev_4_1385 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_1907) = some (18, 18) := by decide
private theorem ev_4_1500 : evalGemmTerm gemmEvalTbl w_4.ptxReads .fp32 (t_2022) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6308) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6308) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_868) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_868) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_983) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_983) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6309) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6309) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_4_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6310) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6310) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6310) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_5_118 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_6408) = some (18, 18) := by decide
private theorem ev_5_233 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2256) = some (18, 18) := by decide
private theorem ev_5_348 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2355) = some (18, 18) := by decide
private theorem ev_5_463 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2454) = some (18, 18) := by decide
private theorem ev_5_578 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2553) = some (18, 18) := by decide
private theorem ev_5_696 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2655) = some (18, 18) := by decide
private theorem ev_5_810 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2753) = some (18, 18) := by decide
private theorem ev_5_924 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2851) = some (18, 18) := by decide
private theorem ev_5_1038 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_2949) = some (18, 18) := by decide
private theorem ev_5_1152 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_3047) = some (18, 18) := by decide
private theorem ev_5_1270 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_3149) = some (18, 18) := by decide
private theorem ev_5_1385 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_3248) = some (18, 18) := by decide
private theorem ev_5_1500 : evalGemmTerm gemmEvalTbl w_5.ptxReads .fp32 (t_3347) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6408) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6408) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6409) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6409) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_5_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6410) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6410) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6410) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_6_118 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_6524) = some (18, 18) := by decide
private theorem ev_6_233 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_3612) = some (18, 18) := by decide
private theorem ev_6_348 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_3726) = some (18, 18) := by decide
private theorem ev_6_463 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_3840) = some (18, 18) := by decide
private theorem ev_6_578 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_3954) = some (18, 18) := by decide
private theorem ev_6_696 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4072) = some (18, 18) := by decide
private theorem ev_6_810 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4186) = some (18, 18) := by decide
private theorem ev_6_924 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4300) = some (18, 18) := by decide
private theorem ev_6_1038 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4414) = some (18, 18) := by decide
private theorem ev_6_1152 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4528) = some (18, 18) := by decide
private theorem ev_6_1270 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4646) = some (18, 18) := by decide
private theorem ev_6_1385 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4761) = some (18, 18) := by decide
private theorem ev_6_1500 : evalGemmTerm gemmEvalTbl w_6.ptxReads .fp32 (t_4876) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6524) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6524) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6525) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6525) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_6_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6526) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6526) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6526) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_7_118 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_6624) = some (18, 18) := by decide
private theorem ev_7_233 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5101) = some (18, 18) := by decide
private theorem ev_7_348 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5199) = some (18, 18) := by decide
private theorem ev_7_463 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5297) = some (18, 18) := by decide
private theorem ev_7_578 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5395) = some (18, 18) := by decide
private theorem ev_7_696 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5497) = some (18, 18) := by decide
private theorem ev_7_810 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5595) = some (18, 18) := by decide
private theorem ev_7_924 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5693) = some (18, 18) := by decide
private theorem ev_7_1038 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5791) = some (18, 18) := by decide
private theorem ev_7_1152 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5889) = some (18, 18) := by decide
private theorem ev_7_1270 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_5991) = some (18, 18) := by decide
private theorem ev_7_1385 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_6090) = some (18, 18) := by decide
private theorem ev_7_1500 : evalGemmTerm gemmEvalTbl w_7.ptxReads .fp32 (t_6189) = some (18, 18) := by decide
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
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6624) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6624) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6625) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6625) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_7_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6626) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6626) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6626) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_8_118 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_6740) = some (18, 18) := by decide
private theorem ev_8_233 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_753) = some (18, 18) := by decide
private theorem ev_8_348 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_868) = some (18, 18) := by decide
private theorem ev_8_463 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_983) = some (18, 18) := by decide
private theorem ev_8_578 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1098) = some (18, 18) := by decide
private theorem ev_8_696 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1217) = some (18, 18) := by decide
private theorem ev_8_810 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1332) = some (18, 18) := by decide
private theorem ev_8_924 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1446) = some (18, 18) := by decide
private theorem ev_8_1038 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1560) = some (18, 18) := by decide
private theorem ev_8_1152 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1674) = some (18, 18) := by decide
private theorem ev_8_1270 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1792) = some (18, 18) := by decide
private theorem ev_8_1385 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_1907) = some (18, 18) := by decide
private theorem ev_8_1500 : evalGemmTerm gemmEvalTbl w_8.ptxReads .fp32 (t_2022) = some (18, 18) := by decide
private theorem write_8_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_8 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_8.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6740) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6740) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_868) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_868) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_983) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_983) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6741) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6741) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_8_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6742) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6742) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6742) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_9_118 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_6840) = some (18, 18) := by decide
private theorem ev_9_233 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2256) = some (18, 18) := by decide
private theorem ev_9_348 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2355) = some (18, 18) := by decide
private theorem ev_9_463 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2454) = some (18, 18) := by decide
private theorem ev_9_578 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2553) = some (18, 18) := by decide
private theorem ev_9_696 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2655) = some (18, 18) := by decide
private theorem ev_9_810 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2753) = some (18, 18) := by decide
private theorem ev_9_924 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2851) = some (18, 18) := by decide
private theorem ev_9_1038 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_2949) = some (18, 18) := by decide
private theorem ev_9_1152 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_3047) = some (18, 18) := by decide
private theorem ev_9_1270 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_3149) = some (18, 18) := by decide
private theorem ev_9_1385 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_3248) = some (18, 18) := by decide
private theorem ev_9_1500 : evalGemmTerm gemmEvalTbl w_9.ptxReads .fp32 (t_3347) = some (18, 18) := by decide
private theorem write_9_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_9 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_9.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6840) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6840) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6841) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6841) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_9_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6842) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6842) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6842) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_10_118 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_6956) = some (18, 18) := by decide
private theorem ev_10_233 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_3612) = some (18, 18) := by decide
private theorem ev_10_348 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_3726) = some (18, 18) := by decide
private theorem ev_10_463 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_3840) = some (18, 18) := by decide
private theorem ev_10_578 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_3954) = some (18, 18) := by decide
private theorem ev_10_696 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4072) = some (18, 18) := by decide
private theorem ev_10_810 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4186) = some (18, 18) := by decide
private theorem ev_10_924 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4300) = some (18, 18) := by decide
private theorem ev_10_1038 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4414) = some (18, 18) := by decide
private theorem ev_10_1152 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4528) = some (18, 18) := by decide
private theorem ev_10_1270 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4646) = some (18, 18) := by decide
private theorem ev_10_1385 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4761) = some (18, 18) := by decide
private theorem ev_10_1500 : evalGemmTerm gemmEvalTbl w_10.ptxReads .fp32 (t_4876) = some (18, 18) := by decide
private theorem write_10_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_10 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_10.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6956) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6956) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6957) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6957) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_10_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_6958) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_6958) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_6958) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_11_118 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_7056) = some (18, 18) := by decide
private theorem ev_11_233 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5101) = some (18, 18) := by decide
private theorem ev_11_348 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5199) = some (18, 18) := by decide
private theorem ev_11_463 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5297) = some (18, 18) := by decide
private theorem ev_11_578 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5395) = some (18, 18) := by decide
private theorem ev_11_696 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5497) = some (18, 18) := by decide
private theorem ev_11_810 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5595) = some (18, 18) := by decide
private theorem ev_11_924 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5693) = some (18, 18) := by decide
private theorem ev_11_1038 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5791) = some (18, 18) := by decide
private theorem ev_11_1152 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5889) = some (18, 18) := by decide
private theorem ev_11_1270 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_5991) = some (18, 18) := by decide
private theorem ev_11_1385 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_6090) = some (18, 18) := by decide
private theorem ev_11_1500 : evalGemmTerm gemmEvalTbl w_11.ptxReads .fp32 (t_6189) = some (18, 18) := by decide
private theorem write_11_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_11 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_11.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_7056) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_7056) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_7057) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_7057) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_11_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_7058) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_7058) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_7058) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_12_118 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_7172) = some (18, 18) := by decide
private theorem ev_12_233 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_753) = some (18, 18) := by decide
private theorem ev_12_348 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_868) = some (18, 18) := by decide
private theorem ev_12_463 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_983) = some (18, 18) := by decide
private theorem ev_12_578 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1098) = some (18, 18) := by decide
private theorem ev_12_696 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1217) = some (18, 18) := by decide
private theorem ev_12_810 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1332) = some (18, 18) := by decide
private theorem ev_12_924 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1446) = some (18, 18) := by decide
private theorem ev_12_1038 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1560) = some (18, 18) := by decide
private theorem ev_12_1152 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1674) = some (18, 18) := by decide
private theorem ev_12_1270 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1792) = some (18, 18) := by decide
private theorem ev_12_1385 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_1907) = some (18, 18) := by decide
private theorem ev_12_1500 : evalGemmTerm gemmEvalTbl w_12.ptxReads .fp32 (t_2022) = some (18, 18) := by decide
private theorem write_12_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_12 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_12.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_7172) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_7172) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_868) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_868) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_983) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_983) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1098) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1099) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1100) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1101) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_7173) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_7173) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1217) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1332) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1446) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1560) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1674) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1675) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1676) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1677) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1678) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1792) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1793) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_1907) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_1908) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2022) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_12_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2023) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2024) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2025) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_2026) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_7174) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_7174) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_7174) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_13_118 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_7272) = some (18, 18) := by decide
private theorem ev_13_233 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2256) = some (18, 18) := by decide
private theorem ev_13_348 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2355) = some (18, 18) := by decide
private theorem ev_13_463 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2454) = some (18, 18) := by decide
private theorem ev_13_578 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2553) = some (18, 18) := by decide
private theorem ev_13_696 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2655) = some (18, 18) := by decide
private theorem ev_13_810 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2753) = some (18, 18) := by decide
private theorem ev_13_924 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2851) = some (18, 18) := by decide
private theorem ev_13_1038 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_2949) = some (18, 18) := by decide
private theorem ev_13_1152 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_3047) = some (18, 18) := by decide
private theorem ev_13_1270 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_3149) = some (18, 18) := by decide
private theorem ev_13_1385 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_3248) = some (18, 18) := by decide
private theorem ev_13_1500 : evalGemmTerm gemmEvalTbl w_13.ptxReads .fp32 (t_3347) = some (18, 18) := by decide
private theorem write_13_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_13 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_13.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_7272) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_7272) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2256) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2355) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2454) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2553) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2554) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2555) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2556) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_7273) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_7273) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2655) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2753) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2851) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_2949) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3047) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3048) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3049) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3050) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3051) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3149) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3150) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3248) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3249) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3347) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_13_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3348) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3349) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3350) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_3351) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_7274) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_7274) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_7274) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_14_118 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_7388) = some (18, 18) := by decide
private theorem ev_14_233 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_3612) = some (18, 18) := by decide
private theorem ev_14_348 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_3726) = some (18, 18) := by decide
private theorem ev_14_463 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_3840) = some (18, 18) := by decide
private theorem ev_14_578 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_3954) = some (18, 18) := by decide
private theorem ev_14_696 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4072) = some (18, 18) := by decide
private theorem ev_14_810 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4186) = some (18, 18) := by decide
private theorem ev_14_924 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4300) = some (18, 18) := by decide
private theorem ev_14_1038 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4414) = some (18, 18) := by decide
private theorem ev_14_1152 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4528) = some (18, 18) := by decide
private theorem ev_14_1270 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4646) = some (18, 18) := by decide
private theorem ev_14_1385 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4761) = some (18, 18) := by decide
private theorem ev_14_1500 : evalGemmTerm gemmEvalTbl w_14.ptxReads .fp32 (t_4876) = some (18, 18) := by decide
private theorem write_14_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_14 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_14.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_7388) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_7388) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3612) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3726) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3840) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3954) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3955) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3956) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_3957) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_7389) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_7389) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4072) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4186) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4300) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4414) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4528) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4529) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4530) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4531) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4532) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4646) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4647) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4761) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4762) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_4876) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_14_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4877) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4878) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4879) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_4880) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_7390) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_7390) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_7390) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
  exact hw_0

private theorem ev_15_118 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_7488) = some (18, 18) := by decide
private theorem ev_15_233 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5101) = some (18, 18) := by decide
private theorem ev_15_348 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5199) = some (18, 18) := by decide
private theorem ev_15_463 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5297) = some (18, 18) := by decide
private theorem ev_15_578 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5395) = some (18, 18) := by decide
private theorem ev_15_696 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5497) = some (18, 18) := by decide
private theorem ev_15_810 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5595) = some (18, 18) := by decide
private theorem ev_15_924 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5693) = some (18, 18) := by decide
private theorem ev_15_1038 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5791) = some (18, 18) := by decide
private theorem ev_15_1152 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5889) = some (18, 18) := by decide
private theorem ev_15_1270 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_5991) = some (18, 18) := by decide
private theorem ev_15_1385 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_6090) = some (18, 18) := by decide
private theorem ev_15_1500 : evalGemmTerm gemmEvalTbl w_15.ptxReads .fp32 (t_6189) = some (18, 18) := by decide
private theorem write_15_holds {unspecified : Unspecified ℝ} {envS0 envHw0 : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hisa : unspecified.WithinIsa) (htc : unspecified.TensorCoreModel)
    (hparams : summary.ParamsWithin envHw0 M0) (hIntRanges : summary.AssumedIntRangesHold envHw0 M0)
    (hruns : summary.DefsRun unspecified envHw0 M0) (hdreads : summary.DefsReadsWithin envHw0 M0)
    (hreads : summary.ReadsWithin w_15 envHw0 M0)
    (hsh0 : EnvShiftAgree envS0 envHw0) (hshRuns : summary.DefsRunShift unspecified envS0 envHw0 M0) :
    ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) w_15.ptxValue := by
  have hagS : EnvGlobalAgree envS0 envS0 := EnvGlobalAgree.refl envS0
  have hagH : EnvGlobalAgree envHw0 envHw0 := EnvGlobalAgree.refl envHw0
  have _ := hisa; have _ := htc; have _ := hparams; have _ := hIntRanges; have _ := hruns; have _ := hdreads; have _ := hreads; have _ := hsh0; have _ := hshRuns; have _ := hagS; have _ := hagH
  have hRdOk := gemmEvalTbl_rdOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hFamOk := gemmEvalTbl_famOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hDotOk := gemmEvalTbl_dotOk hisa htc hparams hIntRanges hruns hdreads hsh0 hshRuns hagS hagH hsh0
  have hdm_118 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_7488) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_7488) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_118
  have hdm_233 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5101) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_233
  have hdm_348 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5199) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_348
  have hdm_463 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5297) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_463
  have hdm_578 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5395) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_578
  have hdm_579 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5396) := ⟨rule_shift_selpExact hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_136 hdm_463.1 hdm_578.1, rule_shift_magSelp hsh0 (exactDag_se 145).1 (exactDag_se 145).2 ck_137 hdm_463.2 hdm_578.2⟩
  have hdm_580 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5397) := ⟨rule_shift_selpExact hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_136 hdm_348.1 hdm_579.1, rule_shift_magSelp hsh0 (exactDag_se 143).1 (exactDag_se 143).2 ck_137 hdm_348.2 hdm_579.2⟩
  have hdm_581 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5398) := ⟨rule_shift_selpExact hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_136 hdm_233.1 hdm_580.1, rule_shift_magSelp hsh0 (exactDag_se 141).1 (exactDag_se 141).2 ck_137 hdm_233.2 hdm_580.2⟩
  have hdm_582 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_7489) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_7489) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_118.1 hdm_581.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_118.2 hdm_581.2⟩
  have hdm_696 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5497) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_696
  have hdm_810 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5595) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_810
  have hdm_924 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5693) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_924
  have hdm_1038 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5791) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_1038
  have hdm_1152 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5889) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_1152
  have hdm_1153 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5890) := ⟨rule_shift_selpExact hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_136 hdm_1038.1 hdm_1152.1, rule_shift_magSelp hsh0 (exactDag_se 175).1 (exactDag_se 175).2 ck_137 hdm_1038.2 hdm_1152.2⟩
  have hdm_1154 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5891) := ⟨rule_shift_selpExact hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_136 hdm_924.1 hdm_1153.1, rule_shift_magSelp hsh0 (exactDag_se 173).1 (exactDag_se 173).2 ck_137 hdm_924.2 hdm_1153.2⟩
  have hdm_1155 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5892) := ⟨rule_shift_selpExact hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_136 hdm_810.1 hdm_1154.1, rule_shift_magSelp hsh0 (exactDag_se 171).1 (exactDag_se 171).2 ck_137 hdm_810.2 hdm_1154.2⟩
  have hdm_1156 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5893) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_696.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_696.2 hdm_1155.2⟩
  have hdm_1270 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_5991) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_1270
  have hdm_1271 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_5992) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1270.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1270.2 hdm_1155.2⟩
  have hdm_1385 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6090) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_1385
  have hdm_1386 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6091) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1385.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1385.2 hdm_1155.2⟩
  have hdm_1500 : ShiftDyHolds summary.shiftSites d_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) ∧ ShiftMagHolds summary.shiftSites m_18 unspecified envS0 envHw0 M0 .fp32 (t_6189) := evalGemmTerm_sound htc hreads hsh0 gemmEvalTbl_rulesValid gemmEvalTbl_leafOk hRdOk hFamOk hDotOk (dIdx := 18) (mIdx := 18) ev_15_1500
  have hdm_1501 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6190) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_138 hdm_1500.1 hdm_1155.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_139 hdm_1500.2 hdm_1155.2⟩
  have hdm_1502 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6191) := ⟨rule_shift_selpExact hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_144 hdm_1386.1 hdm_1501.1, rule_shift_magSelp hsh0 (exactDag_se 179).1 (exactDag_se 179).2 ck_145 hdm_1386.2 hdm_1501.2⟩
  have hdm_1503 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6192) := ⟨rule_shift_selpExact hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_144 hdm_1271.1 hdm_1502.1, rule_shift_magSelp hsh0 (exactDag_se 177).1 (exactDag_se 177).2 ck_145 hdm_1271.2 hdm_1502.2⟩
  have hdm_1504 : ShiftDyHolds summary.shiftSites d_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) ∧ ShiftMagHolds summary.shiftSites m_19 unspecified envS0 envHw0 M0 .fp32 (t_6193) := ⟨rule_shift_selpExact hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_144 hdm_1156.1 hdm_1503.1, rule_shift_magSelp hsh0 (exactDag_se 157).1 (exactDag_se 157).2 ck_145 hdm_1156.2 hdm_1503.2⟩
  have hdm_1505 : ShiftDyHolds summary.shiftSites d_20 unspecified envS0 envHw0 M0 .fp32 (t_7490) ∧ ShiftMagHolds summary.shiftSites m_20 unspecified envS0 envHw0 M0 .fp32 (t_7490) := ⟨rule_shift_fbinArith (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl rfl rfl (fun h => absurd h Bool.false_ne_true) ck_146 hdm_582.1 hdm_1504.1, rule_shift_magFbin (op := FBin.add) (m := { rnd := none, ftz := true, sat := false, approx := false, full := false }) (ty := FTy.f32) rfl rfl (Or.inl rfl) rfl ck_147 hdm_582.2 hdm_1504.2⟩
  have hw_0 : ShiftWriteHolds summary.shiftSites unspecified envS0 envHw0 M0 (WriteDyEst.one .fp32 d_20 (some m_20)) (t_7490) := rule_shift_writeOne_dyMag hdm_1505.1 hdm_1505.2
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
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_0_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_1_fits : WriteFitsAt w_1 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_1_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_2_fits : WriteFitsAt w_2 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_2_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_3_fits : WriteFitsAt w_3 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_3_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_4_fits : WriteFitsAt w_4 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_4_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_5_fits : WriteFitsAt w_5 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_5_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_6_fits : WriteFitsAt w_6 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_6_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_7_fits : WriteFitsAt w_7 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_7_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_8_fits : WriteFitsAt w_8 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_8_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_9_fits : WriteFitsAt w_9 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_9_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_10_fits : WriteFitsAt w_10 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_10_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_11_fits : WriteFitsAt w_11 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_11_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_12_fits : WriteFitsAt w_12 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_12_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_13_fits : WriteFitsAt w_13 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_13_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_14_fits : WriteFitsAt w_14 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_14_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem write_15_fits : WriteFitsAt w_15 := by
  refine ⟨[(WriteDyEst.one .fp32 d_20 (some m_20))], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact ck_148), fun unspecified hisa htc env M0 hreads hparams _ hruns hdreads _ => ?_⟩
  exact ⟨(WriteDyEst.one .fp32 d_20 (some m_20)), List.Mem.head _, shiftWrite_nil_to_writeDyEst (S := summary) rfl (write_15_holds hisa htc hparams hruns.2.2.2.2.2.2.2.1 hruns hdreads hreads (EnvShiftAgree.refl env) (defsRunShift_of_nil rfl hruns))⟩

private theorem wf_chunk_0 : ∀ w ∈ ([w_0, w_1, w_2, w_3, w_4, w_5, w_6, w_7, w_8, w_9, w_10, w_11, w_12, w_13, w_14, w_15] : List WriteSummary), WriteFitsAt w := (wf_cons write_0_fits (wf_cons write_1_fits (wf_cons write_2_fits (wf_cons write_3_fits (wf_cons write_4_fits (wf_cons write_5_fits (wf_cons write_6_fits (wf_cons write_7_fits (wf_cons write_8_fits (wf_cons write_9_fits (wf_cons write_10_fits (wf_cons write_11_fits (wf_cons write_12_fits (wf_cons write_13_fits (wf_cons write_14_fits (wf_cons write_15_fits wf_nil))))))))))))))))

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  exact wf_chunk_0

#print axioms write_fits

end DeepGEMM.sm90_fp8_mqa_logits.eaf9e9d8fe.Numerics
