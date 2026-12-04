import Reconstruct.Numerics.InfReplay
import DeepGEMM.transpose_fp32.sm90_46ff26940f.Internal.Numerics.Summary

/-! Standalone, release-clean (`ProofCore`-only, zero `Check`, zero `ErrorBound`, zero SMT,
zero `sorryAx`, zero `native_decide`) end-to-end Numerics proof for `transpose_fp32` (sm90, `46ff26940f`).

All floating-point error propagation & tolerance inequalities are verified strictly inside
Lean's kernel via ONE balanced `CheckTree` (`by decide`) and linear DAG replay. -/

open PtxSem.Semantics PtxSem.Symbolic Spec Spec.Numerics ErrorBound PtxSem.Symbolic.Reconstruct.Numerics
open DeepGEMM.transpose_fp32.«46ff26940f».Numerics

noncomputable section
namespace DeepGEMM.transpose_fp32.«46ff26940f».Numerics
set_option maxRecDepth 200000
set_option linter.unusedVariables false

private def bm_0 : IntBndMap := summaryBnds summary []
private def bm_1 : IntBndMap := bm_0.set Var.tid 0 ((summary.ntid : ℤ) - 1)
private def fs_0 : List AffForm := []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def checks : CheckTree :=
  
  CheckTree.leaf (WriteDyEst.Fits WriteDyEst.exact (none))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem checks_ok : checks.allTrue = true := by decide

private theorem exact_fd_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) :
    ExactFamilyDef env 0 38 0 1 :=
  exactFamilyDef_of_condExact hruns hagree (List.Mem.head _) fun t k is _ => by
  let env' := envAtIndices env0 fd_0.depth t k fd_0.indices is
  have hag' : EnvGlobalAgree env0 env' := (EnvGlobalAgree.refl env0).envAtIndices fd_0.depth t k (vs := fd_0.indices) rfl is
  have _ := hag'
  exact (condExact_of_noRounding rfl)

private theorem exact_rd_0_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) :
    ExactReadDef env 0 61 0 :=
  exactReadDef_of_condExact hruns hagree (List.Mem.head _) fun t k => by
  let env' := envAt env0 rd_0.depth t k
  have hag' : EnvGlobalAgree env0 env' := (EnvGlobalAgree.refl env0).envAt rd_0.depth t k
  have _ := hag'
  have ced_2 : CondExact unspecified env' M0 (t_27) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_4 : CondExact unspecified env' M0 (t_28) := condExact_app2 rfl ced_2 (condExact_of_noRounding rfl)
  have ced_7 : CondExact unspecified env' M0 (t_37) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_9 : CondExact unspecified env' M0 (t_38) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_10 : CondExact unspecified env' M0 (t_39) := condExact_app1 rfl ced_9
  have ced_12 : CondExact unspecified env' M0 (t_40) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_13 : CondExact unspecified env' M0 (t_41) := condExact_app2 rfl ced_10 ced_12
  have ced_15 : CondExact unspecified env' M0 (t_42) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_17 : CondExact unspecified env' M0 (t_43) := condExact_app1 rfl ced_7
  have ced_19 : CondExact unspecified env' M0 (t_44) := condExact_app2 rfl ced_17 (condExact_of_noRounding rfl)
  have ced_21 : CondExact unspecified env' M0 (t_45) := condExact_app2 rfl ced_19 (condExact_of_noRounding rfl)
  have ced_22 : CondExact unspecified env' M0 (t_46) := condExact_app3 rfl ced_15 (condExact_of_noRounding rfl) ced_21
  have ced_24 : CondExact unspecified env' M0 (t_47) := condExact_app2 rfl ced_22 (condExact_of_noRounding rfl)
  have ced_26 : CondExact unspecified env' M0 (t_48) := condExact_app2 rfl ced_24 (condExact_of_noRounding rfl)
  have ced_28 : CondExact unspecified env' M0 (t_50) := condExact_app2 rfl ced_26 (condExact_of_noRounding rfl)
  have ced_30 : CondExact unspecified env' M0 (t_51) := condExact_app2 rfl ced_28 (condExact_of_noRounding rfl)
  have ced_32 : CondExact unspecified env' M0 (t_52) := condExact_app2 rfl ced_30 (condExact_of_noRounding rfl)
  have ced_33 : CondExact unspecified env' M0 (t_53) := condExact_app2 rfl ced_13 ced_32
  have ced_35 : CondExact unspecified env' M0 (t_55) := condExact_app2 rfl ced_33 (condExact_of_noRounding rfl)
  have ced_37 : CondExact unspecified env' M0 (t_57) := condExact_app2 rfl ced_35 (condExact_of_noRounding rfl)
  have ced_39 : CondExact unspecified env' M0 (t_61) := condExact_app2 rfl ced_37 (condExact_of_noRounding rfl)
  have ced_40 : CondExact unspecified env' M0 (t_62) := condExact_app2 rfl ced_4 ced_39
  have ced_43 : CondExact unspecified env' M0 (t_70) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_44 : CondExact unspecified env' M0 (t_71) := condExact_app2 rfl ced_43 (condExact_of_noRounding rfl)
  have ced_47 : CondExact unspecified env' M0 (t_79) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_48 : CondExact unspecified env' M0 (t_80) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_49 : CondExact unspecified env' M0 (t_81) := condExact_app1 rfl ced_48
  have ced_50 : CondExact unspecified env' M0 (t_82) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_51 : CondExact unspecified env' M0 (t_83) := condExact_app2 rfl ced_49 ced_50
  have ced_52 : CondExact unspecified env' M0 (t_84) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_53 : CondExact unspecified env' M0 (t_85) := condExact_app1 rfl ced_47
  have ced_54 : CondExact unspecified env' M0 (t_86) := condExact_app2 rfl ced_53 (condExact_of_noRounding rfl)
  have ced_55 : CondExact unspecified env' M0 (t_87) := condExact_app2 rfl ced_54 (condExact_of_noRounding rfl)
  have ced_56 : CondExact unspecified env' M0 (t_88) := condExact_app3 rfl ced_52 (condExact_of_noRounding rfl) ced_55
  have ced_57 : CondExact unspecified env' M0 (t_89) := condExact_app2 rfl ced_56 (condExact_of_noRounding rfl)
  have ced_58 : CondExact unspecified env' M0 (t_90) := condExact_app2 rfl ced_57 (condExact_of_noRounding rfl)
  have ced_59 : CondExact unspecified env' M0 (t_91) := condExact_app2 rfl ced_58 (condExact_of_noRounding rfl)
  have ced_61 : CondExact unspecified env' M0 (t_92) := condExact_app2 rfl ced_59 (condExact_of_noRounding rfl)
  have ced_62 : CondExact unspecified env' M0 (t_93) := condExact_app2 rfl ced_61 (condExact_of_noRounding rfl)
  have ced_63 : CondExact unspecified env' M0 (t_94) := condExact_app2 rfl ced_51 ced_62
  have ced_64 : CondExact unspecified env' M0 (t_95) := condExact_app2 rfl ced_63 (condExact_of_noRounding rfl)
  have ced_65 : CondExact unspecified env' M0 (t_96) := condExact_app2 rfl ced_64 (condExact_of_noRounding rfl)
  have ced_66 : CondExact unspecified env' M0 (t_97) := condExact_app2 rfl ced_65 (condExact_of_noRounding rfl)
  have ced_67 : CondExact unspecified env' M0 (t_98) := condExact_app2 rfl ced_44 ced_66
  have ced_68 : CondExact unspecified env' M0 (t_99) := condExact_app1 rfl ced_67
  have ced_69 : CondExact unspecified env' M0 (t_100) := condExact_app2 rfl ced_47 ced_7
  have ced_71 : CondExact unspecified env' M0 (t_102) := condExact_app2 rfl ced_69 (condExact_of_noRounding rfl)
  have ced_72 : CondExact unspecified env' M0 (t_103) := condExact_app2 rfl ced_68 ced_71
  have ced_73 : CondExact unspecified env' M0 (t_104) := condExact_app2 rfl ced_40 ced_72
  have ced_76 : CondExact unspecified env' M0 (t_112) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_77 : CondExact unspecified env' M0 (t_113) := condExact_app2 rfl ced_76 (condExact_of_noRounding rfl)
  have ced_80 : CondExact unspecified env' M0 (t_121) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_81 : CondExact unspecified env' M0 (t_122) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_82 : CondExact unspecified env' M0 (t_123) := condExact_app1 rfl ced_81
  have ced_83 : CondExact unspecified env' M0 (t_124) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_84 : CondExact unspecified env' M0 (t_125) := condExact_app2 rfl ced_82 ced_83
  have ced_85 : CondExact unspecified env' M0 (t_126) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_86 : CondExact unspecified env' M0 (t_127) := condExact_app1 rfl ced_80
  have ced_87 : CondExact unspecified env' M0 (t_128) := condExact_app2 rfl ced_86 (condExact_of_noRounding rfl)
  have ced_88 : CondExact unspecified env' M0 (t_129) := condExact_app2 rfl ced_87 (condExact_of_noRounding rfl)
  have ced_89 : CondExact unspecified env' M0 (t_130) := condExact_app3 rfl ced_85 (condExact_of_noRounding rfl) ced_88
  have ced_90 : CondExact unspecified env' M0 (t_131) := condExact_app2 rfl ced_89 (condExact_of_noRounding rfl)
  have ced_91 : CondExact unspecified env' M0 (t_132) := condExact_app2 rfl ced_90 (condExact_of_noRounding rfl)
  have ced_92 : CondExact unspecified env' M0 (t_133) := condExact_app2 rfl ced_91 (condExact_of_noRounding rfl)
  have ced_93 : CondExact unspecified env' M0 (t_134) := condExact_app2 rfl ced_92 (condExact_of_noRounding rfl)
  have ced_94 : CondExact unspecified env' M0 (t_135) := condExact_app2 rfl ced_84 ced_93
  have ced_95 : CondExact unspecified env' M0 (t_136) := condExact_app2 rfl ced_94 (condExact_of_noRounding rfl)
  have ced_96 : CondExact unspecified env' M0 (t_137) := condExact_app2 rfl ced_95 (condExact_of_noRounding rfl)
  have ced_97 : CondExact unspecified env' M0 (t_138) := condExact_app2 rfl ced_96 (condExact_of_noRounding rfl)
  have ced_98 : CondExact unspecified env' M0 (t_139) := condExact_app2 rfl ced_77 ced_97
  have ced_99 : CondExact unspecified env' M0 (t_140) := condExact_app1 rfl ced_98
  have ced_100 : CondExact unspecified env' M0 (t_141) := condExact_app2 rfl ced_80 ced_7
  have ced_101 : CondExact unspecified env' M0 (t_142) := condExact_app2 rfl ced_100 (condExact_of_noRounding rfl)
  have ced_102 : CondExact unspecified env' M0 (t_143) := condExact_app2 rfl ced_99 ced_101
  have ced_103 : CondExact unspecified env' M0 (t_144) := condExact_app2 rfl ced_73 ced_102
  have ced_106 : CondExact unspecified env' M0 (t_152) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_107 : CondExact unspecified env' M0 (t_153) := condExact_app2 rfl ced_106 (condExact_of_noRounding rfl)
  have ced_110 : CondExact unspecified env' M0 (t_161) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_111 : CondExact unspecified env' M0 (t_162) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_112 : CondExact unspecified env' M0 (t_163) := condExact_app1 rfl ced_111
  have ced_113 : CondExact unspecified env' M0 (t_164) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_114 : CondExact unspecified env' M0 (t_165) := condExact_app2 rfl ced_112 ced_113
  have ced_115 : CondExact unspecified env' M0 (t_166) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_116 : CondExact unspecified env' M0 (t_167) := condExact_app1 rfl ced_110
  have ced_117 : CondExact unspecified env' M0 (t_168) := condExact_app2 rfl ced_116 (condExact_of_noRounding rfl)
  have ced_118 : CondExact unspecified env' M0 (t_169) := condExact_app2 rfl ced_117 (condExact_of_noRounding rfl)
  have ced_119 : CondExact unspecified env' M0 (t_170) := condExact_app3 rfl ced_115 (condExact_of_noRounding rfl) ced_118
  have ced_120 : CondExact unspecified env' M0 (t_171) := condExact_app2 rfl ced_119 (condExact_of_noRounding rfl)
  have ced_121 : CondExact unspecified env' M0 (t_172) := condExact_app2 rfl ced_120 (condExact_of_noRounding rfl)
  have ced_122 : CondExact unspecified env' M0 (t_173) := condExact_app2 rfl ced_121 (condExact_of_noRounding rfl)
  have ced_123 : CondExact unspecified env' M0 (t_174) := condExact_app2 rfl ced_122 (condExact_of_noRounding rfl)
  have ced_124 : CondExact unspecified env' M0 (t_175) := condExact_app2 rfl ced_123 (condExact_of_noRounding rfl)
  have ced_125 : CondExact unspecified env' M0 (t_176) := condExact_app2 rfl ced_114 ced_124
  have ced_126 : CondExact unspecified env' M0 (t_177) := condExact_app2 rfl ced_125 (condExact_of_noRounding rfl)
  have ced_127 : CondExact unspecified env' M0 (t_178) := condExact_app2 rfl ced_126 (condExact_of_noRounding rfl)
  have ced_128 : CondExact unspecified env' M0 (t_179) := condExact_app2 rfl ced_127 (condExact_of_noRounding rfl)
  have ced_129 : CondExact unspecified env' M0 (t_180) := condExact_app2 rfl ced_107 ced_128
  have ced_130 : CondExact unspecified env' M0 (t_181) := condExact_app1 rfl ced_129
  have ced_131 : CondExact unspecified env' M0 (t_182) := condExact_app2 rfl ced_110 ced_7
  have ced_132 : CondExact unspecified env' M0 (t_183) := condExact_app2 rfl ced_131 (condExact_of_noRounding rfl)
  have ced_133 : CondExact unspecified env' M0 (t_184) := condExact_app2 rfl ced_130 ced_132
  have ced_134 : CondExact unspecified env' M0 (t_185) := condExact_app2 rfl ced_103 ced_133
  have ced_137 : CondExact unspecified env' M0 (t_187) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_7 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_138 : CondExact unspecified env' M0 (t_188) := condExact_app1 rfl ced_40
  have ced_139 : CondExact unspecified env' M0 (t_189) := condExact_app2 rfl ced_7 ced_47
  have ced_141 : CondExact unspecified env' M0 (t_191) := condExact_app2 rfl ced_139 (condExact_of_noRounding rfl)
  have ced_142 : CondExact unspecified env' M0 (t_192) := condExact_app2 rfl ced_138 ced_141
  have ced_143 : CondExact unspecified env' M0 (t_193) := condExact_app2 rfl ced_67 ced_142
  have ced_144 : CondExact unspecified env' M0 (t_194) := condExact_app2 rfl ced_80 ced_47
  have ced_145 : CondExact unspecified env' M0 (t_195) := condExact_app2 rfl ced_144 (condExact_of_noRounding rfl)
  have ced_146 : CondExact unspecified env' M0 (t_196) := condExact_app2 rfl ced_99 ced_145
  have ced_147 : CondExact unspecified env' M0 (t_197) := condExact_app2 rfl ced_143 ced_146
  have ced_148 : CondExact unspecified env' M0 (t_198) := condExact_app2 rfl ced_110 ced_47
  have ced_149 : CondExact unspecified env' M0 (t_199) := condExact_app2 rfl ced_148 (condExact_of_noRounding rfl)
  have ced_150 : CondExact unspecified env' M0 (t_200) := condExact_app2 rfl ced_130 ced_149
  have ced_151 : CondExact unspecified env' M0 (t_201) := condExact_app2 rfl ced_147 ced_150
  have ced_153 : CondExact unspecified env' M0 (t_203) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_47 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_154 : CondExact unspecified env' M0 (t_204) := condExact_app2 rfl ced_7 ced_80
  have ced_155 : CondExact unspecified env' M0 (t_205) := condExact_app2 rfl ced_154 (condExact_of_noRounding rfl)
  have ced_156 : CondExact unspecified env' M0 (t_206) := condExact_app2 rfl ced_138 ced_155
  have ced_157 : CondExact unspecified env' M0 (t_207) := condExact_app2 rfl ced_98 ced_156
  have ced_158 : CondExact unspecified env' M0 (t_208) := condExact_app2 rfl ced_47 ced_80
  have ced_159 : CondExact unspecified env' M0 (t_209) := condExact_app2 rfl ced_158 (condExact_of_noRounding rfl)
  have ced_160 : CondExact unspecified env' M0 (t_210) := condExact_app2 rfl ced_68 ced_159
  have ced_161 : CondExact unspecified env' M0 (t_211) := condExact_app2 rfl ced_157 ced_160
  have ced_162 : CondExact unspecified env' M0 (t_212) := condExact_app2 rfl ced_110 ced_80
  have ced_163 : CondExact unspecified env' M0 (t_213) := condExact_app2 rfl ced_162 (condExact_of_noRounding rfl)
  have ced_164 : CondExact unspecified env' M0 (t_214) := condExact_app2 rfl ced_130 ced_163
  have ced_165 : CondExact unspecified env' M0 (t_215) := condExact_app2 rfl ced_161 ced_164
  have ced_167 : CondExact unspecified env' M0 (t_217) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_80 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_168 : CondExact unspecified env' M0 (t_218) := condExact_app2 rfl ced_7 ced_110
  have ced_169 : CondExact unspecified env' M0 (t_219) := condExact_app2 rfl ced_168 (condExact_of_noRounding rfl)
  have ced_170 : CondExact unspecified env' M0 (t_220) := condExact_app2 rfl ced_138 ced_169
  have ced_171 : CondExact unspecified env' M0 (t_221) := condExact_app2 rfl ced_129 ced_170
  have ced_172 : CondExact unspecified env' M0 (t_222) := condExact_app2 rfl ced_47 ced_110
  have ced_173 : CondExact unspecified env' M0 (t_223) := condExact_app2 rfl ced_172 (condExact_of_noRounding rfl)
  have ced_174 : CondExact unspecified env' M0 (t_224) := condExact_app2 rfl ced_68 ced_173
  have ced_175 : CondExact unspecified env' M0 (t_225) := condExact_app2 rfl ced_171 ced_174
  have ced_176 : CondExact unspecified env' M0 (t_226) := condExact_app2 rfl ced_80 ced_110
  have ced_177 : CondExact unspecified env' M0 (t_227) := condExact_app2 rfl ced_176 (condExact_of_noRounding rfl)
  have ced_178 : CondExact unspecified env' M0 (t_228) := condExact_app2 rfl ced_99 ced_177
  have ced_179 : CondExact unspecified env' M0 (t_229) := condExact_app2 rfl ced_175 ced_178
  have ced_181 : CondExact unspecified env' M0 (t_231) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_110 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_183 : CondExact unspecified env' M0 (t_233) := condExact_app3 rfl ced_179 ced_181 (condExact_of_noRounding rfl)
  have ced_184 : CondExact unspecified env' M0 (t_234) := condExact_app3 rfl ced_165 ced_167 ced_183
  have ced_185 : CondExact unspecified env' M0 (t_235) := condExact_app3 rfl ced_151 ced_153 ced_184
  have ced_186 : CondExact unspecified env' M0 (t_236) := condExact_app3 rfl ced_134 ced_137 ced_185
  exact ced_186

private theorem exact_rd_1_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) :
    ExactReadDef env 0 79 0 :=
  exactReadDef_of_condExact hruns hagree (List.Mem.tail _ (List.Mem.head _)) fun t k => by
  let env' := envAt env0 rd_1.depth t k
  have hag' : EnvGlobalAgree env0 env' := (EnvGlobalAgree.refl env0).envAt rd_1.depth t k
  have _ := hag'
  have ced_2 : CondExact unspecified env' M0 (t_250) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_4 : CondExact unspecified env' M0 (t_251) := condExact_app2 rfl ced_2 (condExact_of_noRounding rfl)
  have ced_7 : CondExact unspecified env' M0 (t_258) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_9 : CondExact unspecified env' M0 (t_259) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_10 : CondExact unspecified env' M0 (t_260) := condExact_app1 rfl ced_9
  have ced_12 : CondExact unspecified env' M0 (t_261) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_13 : CondExact unspecified env' M0 (t_262) := condExact_app2 rfl ced_10 ced_12
  have ced_15 : CondExact unspecified env' M0 (t_263) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_17 : CondExact unspecified env' M0 (t_264) := condExact_app1 rfl ced_7
  have ced_19 : CondExact unspecified env' M0 (t_265) := condExact_app2 rfl ced_17 (condExact_of_noRounding rfl)
  have ced_21 : CondExact unspecified env' M0 (t_266) := condExact_app2 rfl ced_19 (condExact_of_noRounding rfl)
  have ced_22 : CondExact unspecified env' M0 (t_267) := condExact_app3 rfl ced_15 (condExact_of_noRounding rfl) ced_21
  have ced_24 : CondExact unspecified env' M0 (t_268) := condExact_app2 rfl ced_22 (condExact_of_noRounding rfl)
  have ced_26 : CondExact unspecified env' M0 (t_269) := condExact_app2 rfl ced_24 (condExact_of_noRounding rfl)
  have ced_28 : CondExact unspecified env' M0 (t_270) := condExact_app2 rfl ced_26 (condExact_of_noRounding rfl)
  have ced_30 : CondExact unspecified env' M0 (t_271) := condExact_app2 rfl ced_28 (condExact_of_noRounding rfl)
  have ced_32 : CondExact unspecified env' M0 (t_272) := condExact_app2 rfl ced_30 (condExact_of_noRounding rfl)
  have ced_33 : CondExact unspecified env' M0 (t_273) := condExact_app2 rfl ced_13 ced_32
  have ced_35 : CondExact unspecified env' M0 (t_274) := condExact_app2 rfl ced_33 (condExact_of_noRounding rfl)
  have ced_37 : CondExact unspecified env' M0 (t_275) := condExact_app2 rfl ced_35 (condExact_of_noRounding rfl)
  have ced_39 : CondExact unspecified env' M0 (t_276) := condExact_app2 rfl ced_37 (condExact_of_noRounding rfl)
  have ced_40 : CondExact unspecified env' M0 (t_277) := condExact_app2 rfl ced_4 ced_39
  have ced_43 : CondExact unspecified env' M0 (t_284) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_44 : CondExact unspecified env' M0 (t_285) := condExact_app2 rfl ced_43 (condExact_of_noRounding rfl)
  have ced_47 : CondExact unspecified env' M0 (t_292) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_48 : CondExact unspecified env' M0 (t_293) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_49 : CondExact unspecified env' M0 (t_294) := condExact_app1 rfl ced_48
  have ced_50 : CondExact unspecified env' M0 (t_295) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_51 : CondExact unspecified env' M0 (t_296) := condExact_app2 rfl ced_49 ced_50
  have ced_52 : CondExact unspecified env' M0 (t_297) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_53 : CondExact unspecified env' M0 (t_298) := condExact_app1 rfl ced_47
  have ced_54 : CondExact unspecified env' M0 (t_299) := condExact_app2 rfl ced_53 (condExact_of_noRounding rfl)
  have ced_55 : CondExact unspecified env' M0 (t_300) := condExact_app2 rfl ced_54 (condExact_of_noRounding rfl)
  have ced_56 : CondExact unspecified env' M0 (t_301) := condExact_app3 rfl ced_52 (condExact_of_noRounding rfl) ced_55
  have ced_57 : CondExact unspecified env' M0 (t_302) := condExact_app2 rfl ced_56 (condExact_of_noRounding rfl)
  have ced_58 : CondExact unspecified env' M0 (t_303) := condExact_app2 rfl ced_57 (condExact_of_noRounding rfl)
  have ced_59 : CondExact unspecified env' M0 (t_304) := condExact_app2 rfl ced_58 (condExact_of_noRounding rfl)
  have ced_61 : CondExact unspecified env' M0 (t_305) := condExact_app2 rfl ced_59 (condExact_of_noRounding rfl)
  have ced_62 : CondExact unspecified env' M0 (t_306) := condExact_app2 rfl ced_61 (condExact_of_noRounding rfl)
  have ced_63 : CondExact unspecified env' M0 (t_307) := condExact_app2 rfl ced_51 ced_62
  have ced_64 : CondExact unspecified env' M0 (t_308) := condExact_app2 rfl ced_63 (condExact_of_noRounding rfl)
  have ced_65 : CondExact unspecified env' M0 (t_309) := condExact_app2 rfl ced_64 (condExact_of_noRounding rfl)
  have ced_66 : CondExact unspecified env' M0 (t_310) := condExact_app2 rfl ced_65 (condExact_of_noRounding rfl)
  have ced_67 : CondExact unspecified env' M0 (t_311) := condExact_app2 rfl ced_44 ced_66
  have ced_68 : CondExact unspecified env' M0 (t_312) := condExact_app1 rfl ced_67
  have ced_69 : CondExact unspecified env' M0 (t_313) := condExact_app2 rfl ced_47 ced_7
  have ced_71 : CondExact unspecified env' M0 (t_314) := condExact_app2 rfl ced_69 (condExact_of_noRounding rfl)
  have ced_72 : CondExact unspecified env' M0 (t_315) := condExact_app2 rfl ced_68 ced_71
  have ced_73 : CondExact unspecified env' M0 (t_316) := condExact_app2 rfl ced_40 ced_72
  have ced_76 : CondExact unspecified env' M0 (t_323) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_77 : CondExact unspecified env' M0 (t_324) := condExact_app2 rfl ced_76 (condExact_of_noRounding rfl)
  have ced_80 : CondExact unspecified env' M0 (t_331) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_81 : CondExact unspecified env' M0 (t_332) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_82 : CondExact unspecified env' M0 (t_333) := condExact_app1 rfl ced_81
  have ced_83 : CondExact unspecified env' M0 (t_334) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_84 : CondExact unspecified env' M0 (t_335) := condExact_app2 rfl ced_82 ced_83
  have ced_85 : CondExact unspecified env' M0 (t_336) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_86 : CondExact unspecified env' M0 (t_337) := condExact_app1 rfl ced_80
  have ced_87 : CondExact unspecified env' M0 (t_338) := condExact_app2 rfl ced_86 (condExact_of_noRounding rfl)
  have ced_88 : CondExact unspecified env' M0 (t_339) := condExact_app2 rfl ced_87 (condExact_of_noRounding rfl)
  have ced_89 : CondExact unspecified env' M0 (t_340) := condExact_app3 rfl ced_85 (condExact_of_noRounding rfl) ced_88
  have ced_90 : CondExact unspecified env' M0 (t_341) := condExact_app2 rfl ced_89 (condExact_of_noRounding rfl)
  have ced_91 : CondExact unspecified env' M0 (t_342) := condExact_app2 rfl ced_90 (condExact_of_noRounding rfl)
  have ced_92 : CondExact unspecified env' M0 (t_343) := condExact_app2 rfl ced_91 (condExact_of_noRounding rfl)
  have ced_93 : CondExact unspecified env' M0 (t_344) := condExact_app2 rfl ced_92 (condExact_of_noRounding rfl)
  have ced_94 : CondExact unspecified env' M0 (t_345) := condExact_app2 rfl ced_84 ced_93
  have ced_95 : CondExact unspecified env' M0 (t_346) := condExact_app2 rfl ced_94 (condExact_of_noRounding rfl)
  have ced_96 : CondExact unspecified env' M0 (t_347) := condExact_app2 rfl ced_95 (condExact_of_noRounding rfl)
  have ced_97 : CondExact unspecified env' M0 (t_348) := condExact_app2 rfl ced_96 (condExact_of_noRounding rfl)
  have ced_98 : CondExact unspecified env' M0 (t_349) := condExact_app2 rfl ced_77 ced_97
  have ced_99 : CondExact unspecified env' M0 (t_350) := condExact_app1 rfl ced_98
  have ced_100 : CondExact unspecified env' M0 (t_351) := condExact_app2 rfl ced_80 ced_7
  have ced_101 : CondExact unspecified env' M0 (t_352) := condExact_app2 rfl ced_100 (condExact_of_noRounding rfl)
  have ced_102 : CondExact unspecified env' M0 (t_353) := condExact_app2 rfl ced_99 ced_101
  have ced_103 : CondExact unspecified env' M0 (t_354) := condExact_app2 rfl ced_73 ced_102
  have ced_106 : CondExact unspecified env' M0 (t_361) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_107 : CondExact unspecified env' M0 (t_362) := condExact_app2 rfl ced_106 (condExact_of_noRounding rfl)
  have ced_110 : CondExact unspecified env' M0 (t_369) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_111 : CondExact unspecified env' M0 (t_370) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_112 : CondExact unspecified env' M0 (t_371) := condExact_app1 rfl ced_111
  have ced_113 : CondExact unspecified env' M0 (t_372) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_114 : CondExact unspecified env' M0 (t_373) := condExact_app2 rfl ced_112 ced_113
  have ced_115 : CondExact unspecified env' M0 (t_374) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_116 : CondExact unspecified env' M0 (t_375) := condExact_app1 rfl ced_110
  have ced_117 : CondExact unspecified env' M0 (t_376) := condExact_app2 rfl ced_116 (condExact_of_noRounding rfl)
  have ced_118 : CondExact unspecified env' M0 (t_377) := condExact_app2 rfl ced_117 (condExact_of_noRounding rfl)
  have ced_119 : CondExact unspecified env' M0 (t_378) := condExact_app3 rfl ced_115 (condExact_of_noRounding rfl) ced_118
  have ced_120 : CondExact unspecified env' M0 (t_379) := condExact_app2 rfl ced_119 (condExact_of_noRounding rfl)
  have ced_121 : CondExact unspecified env' M0 (t_380) := condExact_app2 rfl ced_120 (condExact_of_noRounding rfl)
  have ced_122 : CondExact unspecified env' M0 (t_381) := condExact_app2 rfl ced_121 (condExact_of_noRounding rfl)
  have ced_123 : CondExact unspecified env' M0 (t_382) := condExact_app2 rfl ced_122 (condExact_of_noRounding rfl)
  have ced_124 : CondExact unspecified env' M0 (t_383) := condExact_app2 rfl ced_123 (condExact_of_noRounding rfl)
  have ced_125 : CondExact unspecified env' M0 (t_384) := condExact_app2 rfl ced_114 ced_124
  have ced_126 : CondExact unspecified env' M0 (t_385) := condExact_app2 rfl ced_125 (condExact_of_noRounding rfl)
  have ced_127 : CondExact unspecified env' M0 (t_386) := condExact_app2 rfl ced_126 (condExact_of_noRounding rfl)
  have ced_128 : CondExact unspecified env' M0 (t_387) := condExact_app2 rfl ced_127 (condExact_of_noRounding rfl)
  have ced_129 : CondExact unspecified env' M0 (t_388) := condExact_app2 rfl ced_107 ced_128
  have ced_130 : CondExact unspecified env' M0 (t_389) := condExact_app1 rfl ced_129
  have ced_131 : CondExact unspecified env' M0 (t_390) := condExact_app2 rfl ced_110 ced_7
  have ced_132 : CondExact unspecified env' M0 (t_391) := condExact_app2 rfl ced_131 (condExact_of_noRounding rfl)
  have ced_133 : CondExact unspecified env' M0 (t_392) := condExact_app2 rfl ced_130 ced_132
  have ced_134 : CondExact unspecified env' M0 (t_393) := condExact_app2 rfl ced_103 ced_133
  have ced_137 : CondExact unspecified env' M0 (t_394) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_7 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_138 : CondExact unspecified env' M0 (t_395) := condExact_app1 rfl ced_40
  have ced_139 : CondExact unspecified env' M0 (t_396) := condExact_app2 rfl ced_7 ced_47
  have ced_141 : CondExact unspecified env' M0 (t_397) := condExact_app2 rfl ced_139 (condExact_of_noRounding rfl)
  have ced_142 : CondExact unspecified env' M0 (t_398) := condExact_app2 rfl ced_138 ced_141
  have ced_143 : CondExact unspecified env' M0 (t_399) := condExact_app2 rfl ced_67 ced_142
  have ced_144 : CondExact unspecified env' M0 (t_400) := condExact_app2 rfl ced_80 ced_47
  have ced_145 : CondExact unspecified env' M0 (t_401) := condExact_app2 rfl ced_144 (condExact_of_noRounding rfl)
  have ced_146 : CondExact unspecified env' M0 (t_402) := condExact_app2 rfl ced_99 ced_145
  have ced_147 : CondExact unspecified env' M0 (t_403) := condExact_app2 rfl ced_143 ced_146
  have ced_148 : CondExact unspecified env' M0 (t_404) := condExact_app2 rfl ced_110 ced_47
  have ced_149 : CondExact unspecified env' M0 (t_405) := condExact_app2 rfl ced_148 (condExact_of_noRounding rfl)
  have ced_150 : CondExact unspecified env' M0 (t_406) := condExact_app2 rfl ced_130 ced_149
  have ced_151 : CondExact unspecified env' M0 (t_407) := condExact_app2 rfl ced_147 ced_150
  have ced_153 : CondExact unspecified env' M0 (t_408) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_47 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_154 : CondExact unspecified env' M0 (t_409) := condExact_app2 rfl ced_7 ced_80
  have ced_155 : CondExact unspecified env' M0 (t_410) := condExact_app2 rfl ced_154 (condExact_of_noRounding rfl)
  have ced_156 : CondExact unspecified env' M0 (t_411) := condExact_app2 rfl ced_138 ced_155
  have ced_157 : CondExact unspecified env' M0 (t_412) := condExact_app2 rfl ced_98 ced_156
  have ced_158 : CondExact unspecified env' M0 (t_413) := condExact_app2 rfl ced_47 ced_80
  have ced_159 : CondExact unspecified env' M0 (t_414) := condExact_app2 rfl ced_158 (condExact_of_noRounding rfl)
  have ced_160 : CondExact unspecified env' M0 (t_415) := condExact_app2 rfl ced_68 ced_159
  have ced_161 : CondExact unspecified env' M0 (t_416) := condExact_app2 rfl ced_157 ced_160
  have ced_162 : CondExact unspecified env' M0 (t_417) := condExact_app2 rfl ced_110 ced_80
  have ced_163 : CondExact unspecified env' M0 (t_418) := condExact_app2 rfl ced_162 (condExact_of_noRounding rfl)
  have ced_164 : CondExact unspecified env' M0 (t_419) := condExact_app2 rfl ced_130 ced_163
  have ced_165 : CondExact unspecified env' M0 (t_420) := condExact_app2 rfl ced_161 ced_164
  have ced_167 : CondExact unspecified env' M0 (t_421) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_80 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_168 : CondExact unspecified env' M0 (t_422) := condExact_app2 rfl ced_7 ced_110
  have ced_169 : CondExact unspecified env' M0 (t_423) := condExact_app2 rfl ced_168 (condExact_of_noRounding rfl)
  have ced_170 : CondExact unspecified env' M0 (t_424) := condExact_app2 rfl ced_138 ced_169
  have ced_171 : CondExact unspecified env' M0 (t_425) := condExact_app2 rfl ced_129 ced_170
  have ced_172 : CondExact unspecified env' M0 (t_426) := condExact_app2 rfl ced_47 ced_110
  have ced_173 : CondExact unspecified env' M0 (t_427) := condExact_app2 rfl ced_172 (condExact_of_noRounding rfl)
  have ced_174 : CondExact unspecified env' M0 (t_428) := condExact_app2 rfl ced_68 ced_173
  have ced_175 : CondExact unspecified env' M0 (t_429) := condExact_app2 rfl ced_171 ced_174
  have ced_176 : CondExact unspecified env' M0 (t_430) := condExact_app2 rfl ced_80 ced_110
  have ced_177 : CondExact unspecified env' M0 (t_431) := condExact_app2 rfl ced_176 (condExact_of_noRounding rfl)
  have ced_178 : CondExact unspecified env' M0 (t_432) := condExact_app2 rfl ced_99 ced_177
  have ced_179 : CondExact unspecified env' M0 (t_433) := condExact_app2 rfl ced_175 ced_178
  have ced_181 : CondExact unspecified env' M0 (t_434) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_110 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_183 : CondExact unspecified env' M0 (t_436) := condExact_app3 rfl ced_179 ced_181 (condExact_of_noRounding rfl)
  have ced_184 : CondExact unspecified env' M0 (t_437) := condExact_app3 rfl ced_165 ced_167 ced_183
  have ced_185 : CondExact unspecified env' M0 (t_438) := condExact_app3 rfl ced_151 ced_153 ced_184
  have ced_186 : CondExact unspecified env' M0 (t_439) := condExact_app3 rfl ced_134 ced_137 ced_185
  exact ced_186

private theorem exact_rd_2_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) :
    ExactReadDef env 0 97 0 :=
  exactReadDef_of_condExact hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) fun t k => by
  let env' := envAt env0 rd_2.depth t k
  have hag' : EnvGlobalAgree env0 env' := (EnvGlobalAgree.refl env0).envAt rd_2.depth t k
  have _ := hag'
  have ced_2 : CondExact unspecified env' M0 (t_454) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_4 : CondExact unspecified env' M0 (t_455) := condExact_app2 rfl ced_2 (condExact_of_noRounding rfl)
  have ced_7 : CondExact unspecified env' M0 (t_462) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_9 : CondExact unspecified env' M0 (t_463) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_10 : CondExact unspecified env' M0 (t_464) := condExact_app1 rfl ced_9
  have ced_12 : CondExact unspecified env' M0 (t_465) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_13 : CondExact unspecified env' M0 (t_466) := condExact_app2 rfl ced_10 ced_12
  have ced_15 : CondExact unspecified env' M0 (t_467) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_17 : CondExact unspecified env' M0 (t_468) := condExact_app1 rfl ced_7
  have ced_19 : CondExact unspecified env' M0 (t_469) := condExact_app2 rfl ced_17 (condExact_of_noRounding rfl)
  have ced_21 : CondExact unspecified env' M0 (t_470) := condExact_app2 rfl ced_19 (condExact_of_noRounding rfl)
  have ced_22 : CondExact unspecified env' M0 (t_471) := condExact_app3 rfl ced_15 (condExact_of_noRounding rfl) ced_21
  have ced_24 : CondExact unspecified env' M0 (t_472) := condExact_app2 rfl ced_22 (condExact_of_noRounding rfl)
  have ced_26 : CondExact unspecified env' M0 (t_473) := condExact_app2 rfl ced_24 (condExact_of_noRounding rfl)
  have ced_28 : CondExact unspecified env' M0 (t_474) := condExact_app2 rfl ced_26 (condExact_of_noRounding rfl)
  have ced_30 : CondExact unspecified env' M0 (t_475) := condExact_app2 rfl ced_28 (condExact_of_noRounding rfl)
  have ced_32 : CondExact unspecified env' M0 (t_476) := condExact_app2 rfl ced_30 (condExact_of_noRounding rfl)
  have ced_33 : CondExact unspecified env' M0 (t_477) := condExact_app2 rfl ced_13 ced_32
  have ced_35 : CondExact unspecified env' M0 (t_478) := condExact_app2 rfl ced_33 (condExact_of_noRounding rfl)
  have ced_37 : CondExact unspecified env' M0 (t_479) := condExact_app2 rfl ced_35 (condExact_of_noRounding rfl)
  have ced_39 : CondExact unspecified env' M0 (t_480) := condExact_app2 rfl ced_37 (condExact_of_noRounding rfl)
  have ced_40 : CondExact unspecified env' M0 (t_481) := condExact_app2 rfl ced_4 ced_39
  have ced_43 : CondExact unspecified env' M0 (t_488) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_44 : CondExact unspecified env' M0 (t_489) := condExact_app2 rfl ced_43 (condExact_of_noRounding rfl)
  have ced_47 : CondExact unspecified env' M0 (t_496) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_48 : CondExact unspecified env' M0 (t_497) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_49 : CondExact unspecified env' M0 (t_498) := condExact_app1 rfl ced_48
  have ced_50 : CondExact unspecified env' M0 (t_499) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_51 : CondExact unspecified env' M0 (t_500) := condExact_app2 rfl ced_49 ced_50
  have ced_52 : CondExact unspecified env' M0 (t_501) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_53 : CondExact unspecified env' M0 (t_502) := condExact_app1 rfl ced_47
  have ced_54 : CondExact unspecified env' M0 (t_503) := condExact_app2 rfl ced_53 (condExact_of_noRounding rfl)
  have ced_55 : CondExact unspecified env' M0 (t_504) := condExact_app2 rfl ced_54 (condExact_of_noRounding rfl)
  have ced_56 : CondExact unspecified env' M0 (t_505) := condExact_app3 rfl ced_52 (condExact_of_noRounding rfl) ced_55
  have ced_57 : CondExact unspecified env' M0 (t_506) := condExact_app2 rfl ced_56 (condExact_of_noRounding rfl)
  have ced_58 : CondExact unspecified env' M0 (t_507) := condExact_app2 rfl ced_57 (condExact_of_noRounding rfl)
  have ced_59 : CondExact unspecified env' M0 (t_508) := condExact_app2 rfl ced_58 (condExact_of_noRounding rfl)
  have ced_61 : CondExact unspecified env' M0 (t_509) := condExact_app2 rfl ced_59 (condExact_of_noRounding rfl)
  have ced_62 : CondExact unspecified env' M0 (t_510) := condExact_app2 rfl ced_61 (condExact_of_noRounding rfl)
  have ced_63 : CondExact unspecified env' M0 (t_511) := condExact_app2 rfl ced_51 ced_62
  have ced_64 : CondExact unspecified env' M0 (t_512) := condExact_app2 rfl ced_63 (condExact_of_noRounding rfl)
  have ced_65 : CondExact unspecified env' M0 (t_513) := condExact_app2 rfl ced_64 (condExact_of_noRounding rfl)
  have ced_66 : CondExact unspecified env' M0 (t_514) := condExact_app2 rfl ced_65 (condExact_of_noRounding rfl)
  have ced_67 : CondExact unspecified env' M0 (t_515) := condExact_app2 rfl ced_44 ced_66
  have ced_68 : CondExact unspecified env' M0 (t_516) := condExact_app1 rfl ced_67
  have ced_69 : CondExact unspecified env' M0 (t_517) := condExact_app2 rfl ced_47 ced_7
  have ced_71 : CondExact unspecified env' M0 (t_518) := condExact_app2 rfl ced_69 (condExact_of_noRounding rfl)
  have ced_72 : CondExact unspecified env' M0 (t_519) := condExact_app2 rfl ced_68 ced_71
  have ced_73 : CondExact unspecified env' M0 (t_520) := condExact_app2 rfl ced_40 ced_72
  have ced_76 : CondExact unspecified env' M0 (t_527) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_77 : CondExact unspecified env' M0 (t_528) := condExact_app2 rfl ced_76 (condExact_of_noRounding rfl)
  have ced_80 : CondExact unspecified env' M0 (t_535) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_81 : CondExact unspecified env' M0 (t_536) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_82 : CondExact unspecified env' M0 (t_537) := condExact_app1 rfl ced_81
  have ced_83 : CondExact unspecified env' M0 (t_538) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_84 : CondExact unspecified env' M0 (t_539) := condExact_app2 rfl ced_82 ced_83
  have ced_85 : CondExact unspecified env' M0 (t_540) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_86 : CondExact unspecified env' M0 (t_541) := condExact_app1 rfl ced_80
  have ced_87 : CondExact unspecified env' M0 (t_542) := condExact_app2 rfl ced_86 (condExact_of_noRounding rfl)
  have ced_88 : CondExact unspecified env' M0 (t_543) := condExact_app2 rfl ced_87 (condExact_of_noRounding rfl)
  have ced_89 : CondExact unspecified env' M0 (t_544) := condExact_app3 rfl ced_85 (condExact_of_noRounding rfl) ced_88
  have ced_90 : CondExact unspecified env' M0 (t_545) := condExact_app2 rfl ced_89 (condExact_of_noRounding rfl)
  have ced_91 : CondExact unspecified env' M0 (t_546) := condExact_app2 rfl ced_90 (condExact_of_noRounding rfl)
  have ced_92 : CondExact unspecified env' M0 (t_547) := condExact_app2 rfl ced_91 (condExact_of_noRounding rfl)
  have ced_93 : CondExact unspecified env' M0 (t_548) := condExact_app2 rfl ced_92 (condExact_of_noRounding rfl)
  have ced_94 : CondExact unspecified env' M0 (t_549) := condExact_app2 rfl ced_84 ced_93
  have ced_95 : CondExact unspecified env' M0 (t_550) := condExact_app2 rfl ced_94 (condExact_of_noRounding rfl)
  have ced_96 : CondExact unspecified env' M0 (t_551) := condExact_app2 rfl ced_95 (condExact_of_noRounding rfl)
  have ced_97 : CondExact unspecified env' M0 (t_552) := condExact_app2 rfl ced_96 (condExact_of_noRounding rfl)
  have ced_98 : CondExact unspecified env' M0 (t_553) := condExact_app2 rfl ced_77 ced_97
  have ced_99 : CondExact unspecified env' M0 (t_554) := condExact_app1 rfl ced_98
  have ced_100 : CondExact unspecified env' M0 (t_555) := condExact_app2 rfl ced_80 ced_7
  have ced_101 : CondExact unspecified env' M0 (t_556) := condExact_app2 rfl ced_100 (condExact_of_noRounding rfl)
  have ced_102 : CondExact unspecified env' M0 (t_557) := condExact_app2 rfl ced_99 ced_101
  have ced_103 : CondExact unspecified env' M0 (t_558) := condExact_app2 rfl ced_73 ced_102
  have ced_106 : CondExact unspecified env' M0 (t_565) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_107 : CondExact unspecified env' M0 (t_566) := condExact_app2 rfl ced_106 (condExact_of_noRounding rfl)
  have ced_110 : CondExact unspecified env' M0 (t_573) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_111 : CondExact unspecified env' M0 (t_574) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_112 : CondExact unspecified env' M0 (t_575) := condExact_app1 rfl ced_111
  have ced_113 : CondExact unspecified env' M0 (t_576) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_114 : CondExact unspecified env' M0 (t_577) := condExact_app2 rfl ced_112 ced_113
  have ced_115 : CondExact unspecified env' M0 (t_578) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_116 : CondExact unspecified env' M0 (t_579) := condExact_app1 rfl ced_110
  have ced_117 : CondExact unspecified env' M0 (t_580) := condExact_app2 rfl ced_116 (condExact_of_noRounding rfl)
  have ced_118 : CondExact unspecified env' M0 (t_581) := condExact_app2 rfl ced_117 (condExact_of_noRounding rfl)
  have ced_119 : CondExact unspecified env' M0 (t_582) := condExact_app3 rfl ced_115 (condExact_of_noRounding rfl) ced_118
  have ced_120 : CondExact unspecified env' M0 (t_583) := condExact_app2 rfl ced_119 (condExact_of_noRounding rfl)
  have ced_121 : CondExact unspecified env' M0 (t_584) := condExact_app2 rfl ced_120 (condExact_of_noRounding rfl)
  have ced_122 : CondExact unspecified env' M0 (t_585) := condExact_app2 rfl ced_121 (condExact_of_noRounding rfl)
  have ced_123 : CondExact unspecified env' M0 (t_586) := condExact_app2 rfl ced_122 (condExact_of_noRounding rfl)
  have ced_124 : CondExact unspecified env' M0 (t_587) := condExact_app2 rfl ced_123 (condExact_of_noRounding rfl)
  have ced_125 : CondExact unspecified env' M0 (t_588) := condExact_app2 rfl ced_114 ced_124
  have ced_126 : CondExact unspecified env' M0 (t_589) := condExact_app2 rfl ced_125 (condExact_of_noRounding rfl)
  have ced_127 : CondExact unspecified env' M0 (t_590) := condExact_app2 rfl ced_126 (condExact_of_noRounding rfl)
  have ced_128 : CondExact unspecified env' M0 (t_591) := condExact_app2 rfl ced_127 (condExact_of_noRounding rfl)
  have ced_129 : CondExact unspecified env' M0 (t_592) := condExact_app2 rfl ced_107 ced_128
  have ced_130 : CondExact unspecified env' M0 (t_593) := condExact_app1 rfl ced_129
  have ced_131 : CondExact unspecified env' M0 (t_594) := condExact_app2 rfl ced_110 ced_7
  have ced_132 : CondExact unspecified env' M0 (t_595) := condExact_app2 rfl ced_131 (condExact_of_noRounding rfl)
  have ced_133 : CondExact unspecified env' M0 (t_596) := condExact_app2 rfl ced_130 ced_132
  have ced_134 : CondExact unspecified env' M0 (t_597) := condExact_app2 rfl ced_103 ced_133
  have ced_137 : CondExact unspecified env' M0 (t_598) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_7 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_138 : CondExact unspecified env' M0 (t_599) := condExact_app1 rfl ced_40
  have ced_139 : CondExact unspecified env' M0 (t_600) := condExact_app2 rfl ced_7 ced_47
  have ced_141 : CondExact unspecified env' M0 (t_601) := condExact_app2 rfl ced_139 (condExact_of_noRounding rfl)
  have ced_142 : CondExact unspecified env' M0 (t_602) := condExact_app2 rfl ced_138 ced_141
  have ced_143 : CondExact unspecified env' M0 (t_603) := condExact_app2 rfl ced_67 ced_142
  have ced_144 : CondExact unspecified env' M0 (t_604) := condExact_app2 rfl ced_80 ced_47
  have ced_145 : CondExact unspecified env' M0 (t_605) := condExact_app2 rfl ced_144 (condExact_of_noRounding rfl)
  have ced_146 : CondExact unspecified env' M0 (t_606) := condExact_app2 rfl ced_99 ced_145
  have ced_147 : CondExact unspecified env' M0 (t_607) := condExact_app2 rfl ced_143 ced_146
  have ced_148 : CondExact unspecified env' M0 (t_608) := condExact_app2 rfl ced_110 ced_47
  have ced_149 : CondExact unspecified env' M0 (t_609) := condExact_app2 rfl ced_148 (condExact_of_noRounding rfl)
  have ced_150 : CondExact unspecified env' M0 (t_610) := condExact_app2 rfl ced_130 ced_149
  have ced_151 : CondExact unspecified env' M0 (t_611) := condExact_app2 rfl ced_147 ced_150
  have ced_153 : CondExact unspecified env' M0 (t_612) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_47 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_154 : CondExact unspecified env' M0 (t_613) := condExact_app2 rfl ced_7 ced_80
  have ced_155 : CondExact unspecified env' M0 (t_614) := condExact_app2 rfl ced_154 (condExact_of_noRounding rfl)
  have ced_156 : CondExact unspecified env' M0 (t_615) := condExact_app2 rfl ced_138 ced_155
  have ced_157 : CondExact unspecified env' M0 (t_616) := condExact_app2 rfl ced_98 ced_156
  have ced_158 : CondExact unspecified env' M0 (t_617) := condExact_app2 rfl ced_47 ced_80
  have ced_159 : CondExact unspecified env' M0 (t_618) := condExact_app2 rfl ced_158 (condExact_of_noRounding rfl)
  have ced_160 : CondExact unspecified env' M0 (t_619) := condExact_app2 rfl ced_68 ced_159
  have ced_161 : CondExact unspecified env' M0 (t_620) := condExact_app2 rfl ced_157 ced_160
  have ced_162 : CondExact unspecified env' M0 (t_621) := condExact_app2 rfl ced_110 ced_80
  have ced_163 : CondExact unspecified env' M0 (t_622) := condExact_app2 rfl ced_162 (condExact_of_noRounding rfl)
  have ced_164 : CondExact unspecified env' M0 (t_623) := condExact_app2 rfl ced_130 ced_163
  have ced_165 : CondExact unspecified env' M0 (t_624) := condExact_app2 rfl ced_161 ced_164
  have ced_167 : CondExact unspecified env' M0 (t_625) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_80 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_168 : CondExact unspecified env' M0 (t_626) := condExact_app2 rfl ced_7 ced_110
  have ced_169 : CondExact unspecified env' M0 (t_627) := condExact_app2 rfl ced_168 (condExact_of_noRounding rfl)
  have ced_170 : CondExact unspecified env' M0 (t_628) := condExact_app2 rfl ced_138 ced_169
  have ced_171 : CondExact unspecified env' M0 (t_629) := condExact_app2 rfl ced_129 ced_170
  have ced_172 : CondExact unspecified env' M0 (t_630) := condExact_app2 rfl ced_47 ced_110
  have ced_173 : CondExact unspecified env' M0 (t_631) := condExact_app2 rfl ced_172 (condExact_of_noRounding rfl)
  have ced_174 : CondExact unspecified env' M0 (t_632) := condExact_app2 rfl ced_68 ced_173
  have ced_175 : CondExact unspecified env' M0 (t_633) := condExact_app2 rfl ced_171 ced_174
  have ced_176 : CondExact unspecified env' M0 (t_634) := condExact_app2 rfl ced_80 ced_110
  have ced_177 : CondExact unspecified env' M0 (t_635) := condExact_app2 rfl ced_176 (condExact_of_noRounding rfl)
  have ced_178 : CondExact unspecified env' M0 (t_636) := condExact_app2 rfl ced_99 ced_177
  have ced_179 : CondExact unspecified env' M0 (t_637) := condExact_app2 rfl ced_175 ced_178
  have ced_181 : CondExact unspecified env' M0 (t_638) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_110 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_183 : CondExact unspecified env' M0 (t_640) := condExact_app3 rfl ced_179 ced_181 (condExact_of_noRounding rfl)
  have ced_184 : CondExact unspecified env' M0 (t_641) := condExact_app3 rfl ced_165 ced_167 ced_183
  have ced_185 : CondExact unspecified env' M0 (t_642) := condExact_app3 rfl ced_151 ced_153 ced_184
  have ced_186 : CondExact unspecified env' M0 (t_643) := condExact_app3 rfl ced_134 ced_137 ced_185
  exact ced_186

private theorem exact_rd_3_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) :
    ExactReadDef env 0 115 0 :=
  exactReadDef_of_condExact hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) fun t k => by
  let env' := envAt env0 rd_3.depth t k
  have hag' : EnvGlobalAgree env0 env' := (EnvGlobalAgree.refl env0).envAt rd_3.depth t k
  have _ := hag'
  have ced_2 : CondExact unspecified env' M0 (t_658) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_4 : CondExact unspecified env' M0 (t_659) := condExact_app2 rfl ced_2 (condExact_of_noRounding rfl)
  have ced_7 : CondExact unspecified env' M0 (t_666) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_9 : CondExact unspecified env' M0 (t_667) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_10 : CondExact unspecified env' M0 (t_668) := condExact_app1 rfl ced_9
  have ced_12 : CondExact unspecified env' M0 (t_669) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_13 : CondExact unspecified env' M0 (t_670) := condExact_app2 rfl ced_10 ced_12
  have ced_15 : CondExact unspecified env' M0 (t_671) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_17 : CondExact unspecified env' M0 (t_672) := condExact_app1 rfl ced_7
  have ced_19 : CondExact unspecified env' M0 (t_673) := condExact_app2 rfl ced_17 (condExact_of_noRounding rfl)
  have ced_21 : CondExact unspecified env' M0 (t_674) := condExact_app2 rfl ced_19 (condExact_of_noRounding rfl)
  have ced_22 : CondExact unspecified env' M0 (t_675) := condExact_app3 rfl ced_15 (condExact_of_noRounding rfl) ced_21
  have ced_24 : CondExact unspecified env' M0 (t_676) := condExact_app2 rfl ced_22 (condExact_of_noRounding rfl)
  have ced_26 : CondExact unspecified env' M0 (t_677) := condExact_app2 rfl ced_24 (condExact_of_noRounding rfl)
  have ced_28 : CondExact unspecified env' M0 (t_678) := condExact_app2 rfl ced_26 (condExact_of_noRounding rfl)
  have ced_30 : CondExact unspecified env' M0 (t_679) := condExact_app2 rfl ced_28 (condExact_of_noRounding rfl)
  have ced_32 : CondExact unspecified env' M0 (t_680) := condExact_app2 rfl ced_30 (condExact_of_noRounding rfl)
  have ced_33 : CondExact unspecified env' M0 (t_681) := condExact_app2 rfl ced_13 ced_32
  have ced_35 : CondExact unspecified env' M0 (t_682) := condExact_app2 rfl ced_33 (condExact_of_noRounding rfl)
  have ced_37 : CondExact unspecified env' M0 (t_683) := condExact_app2 rfl ced_35 (condExact_of_noRounding rfl)
  have ced_39 : CondExact unspecified env' M0 (t_684) := condExact_app2 rfl ced_37 (condExact_of_noRounding rfl)
  have ced_40 : CondExact unspecified env' M0 (t_685) := condExact_app2 rfl ced_4 ced_39
  have ced_43 : CondExact unspecified env' M0 (t_692) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_44 : CondExact unspecified env' M0 (t_693) := condExact_app2 rfl ced_43 (condExact_of_noRounding rfl)
  have ced_47 : CondExact unspecified env' M0 (t_700) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_48 : CondExact unspecified env' M0 (t_701) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_49 : CondExact unspecified env' M0 (t_702) := condExact_app1 rfl ced_48
  have ced_50 : CondExact unspecified env' M0 (t_703) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_51 : CondExact unspecified env' M0 (t_704) := condExact_app2 rfl ced_49 ced_50
  have ced_52 : CondExact unspecified env' M0 (t_705) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_53 : CondExact unspecified env' M0 (t_706) := condExact_app1 rfl ced_47
  have ced_54 : CondExact unspecified env' M0 (t_707) := condExact_app2 rfl ced_53 (condExact_of_noRounding rfl)
  have ced_55 : CondExact unspecified env' M0 (t_708) := condExact_app2 rfl ced_54 (condExact_of_noRounding rfl)
  have ced_56 : CondExact unspecified env' M0 (t_709) := condExact_app3 rfl ced_52 (condExact_of_noRounding rfl) ced_55
  have ced_57 : CondExact unspecified env' M0 (t_710) := condExact_app2 rfl ced_56 (condExact_of_noRounding rfl)
  have ced_58 : CondExact unspecified env' M0 (t_711) := condExact_app2 rfl ced_57 (condExact_of_noRounding rfl)
  have ced_59 : CondExact unspecified env' M0 (t_712) := condExact_app2 rfl ced_58 (condExact_of_noRounding rfl)
  have ced_61 : CondExact unspecified env' M0 (t_713) := condExact_app2 rfl ced_59 (condExact_of_noRounding rfl)
  have ced_62 : CondExact unspecified env' M0 (t_714) := condExact_app2 rfl ced_61 (condExact_of_noRounding rfl)
  have ced_63 : CondExact unspecified env' M0 (t_715) := condExact_app2 rfl ced_51 ced_62
  have ced_64 : CondExact unspecified env' M0 (t_716) := condExact_app2 rfl ced_63 (condExact_of_noRounding rfl)
  have ced_65 : CondExact unspecified env' M0 (t_717) := condExact_app2 rfl ced_64 (condExact_of_noRounding rfl)
  have ced_66 : CondExact unspecified env' M0 (t_718) := condExact_app2 rfl ced_65 (condExact_of_noRounding rfl)
  have ced_67 : CondExact unspecified env' M0 (t_719) := condExact_app2 rfl ced_44 ced_66
  have ced_68 : CondExact unspecified env' M0 (t_720) := condExact_app1 rfl ced_67
  have ced_69 : CondExact unspecified env' M0 (t_721) := condExact_app2 rfl ced_47 ced_7
  have ced_71 : CondExact unspecified env' M0 (t_722) := condExact_app2 rfl ced_69 (condExact_of_noRounding rfl)
  have ced_72 : CondExact unspecified env' M0 (t_723) := condExact_app2 rfl ced_68 ced_71
  have ced_73 : CondExact unspecified env' M0 (t_724) := condExact_app2 rfl ced_40 ced_72
  have ced_76 : CondExact unspecified env' M0 (t_731) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_77 : CondExact unspecified env' M0 (t_732) := condExact_app2 rfl ced_76 (condExact_of_noRounding rfl)
  have ced_80 : CondExact unspecified env' M0 (t_739) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_81 : CondExact unspecified env' M0 (t_740) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_82 : CondExact unspecified env' M0 (t_741) := condExact_app1 rfl ced_81
  have ced_83 : CondExact unspecified env' M0 (t_742) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_84 : CondExact unspecified env' M0 (t_743) := condExact_app2 rfl ced_82 ced_83
  have ced_85 : CondExact unspecified env' M0 (t_744) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_86 : CondExact unspecified env' M0 (t_745) := condExact_app1 rfl ced_80
  have ced_87 : CondExact unspecified env' M0 (t_746) := condExact_app2 rfl ced_86 (condExact_of_noRounding rfl)
  have ced_88 : CondExact unspecified env' M0 (t_747) := condExact_app2 rfl ced_87 (condExact_of_noRounding rfl)
  have ced_89 : CondExact unspecified env' M0 (t_748) := condExact_app3 rfl ced_85 (condExact_of_noRounding rfl) ced_88
  have ced_90 : CondExact unspecified env' M0 (t_749) := condExact_app2 rfl ced_89 (condExact_of_noRounding rfl)
  have ced_91 : CondExact unspecified env' M0 (t_750) := condExact_app2 rfl ced_90 (condExact_of_noRounding rfl)
  have ced_92 : CondExact unspecified env' M0 (t_751) := condExact_app2 rfl ced_91 (condExact_of_noRounding rfl)
  have ced_93 : CondExact unspecified env' M0 (t_752) := condExact_app2 rfl ced_92 (condExact_of_noRounding rfl)
  have ced_94 : CondExact unspecified env' M0 (t_753) := condExact_app2 rfl ced_84 ced_93
  have ced_95 : CondExact unspecified env' M0 (t_754) := condExact_app2 rfl ced_94 (condExact_of_noRounding rfl)
  have ced_96 : CondExact unspecified env' M0 (t_755) := condExact_app2 rfl ced_95 (condExact_of_noRounding rfl)
  have ced_97 : CondExact unspecified env' M0 (t_756) := condExact_app2 rfl ced_96 (condExact_of_noRounding rfl)
  have ced_98 : CondExact unspecified env' M0 (t_757) := condExact_app2 rfl ced_77 ced_97
  have ced_99 : CondExact unspecified env' M0 (t_758) := condExact_app1 rfl ced_98
  have ced_100 : CondExact unspecified env' M0 (t_759) := condExact_app2 rfl ced_80 ced_7
  have ced_101 : CondExact unspecified env' M0 (t_760) := condExact_app2 rfl ced_100 (condExact_of_noRounding rfl)
  have ced_102 : CondExact unspecified env' M0 (t_761) := condExact_app2 rfl ced_99 ced_101
  have ced_103 : CondExact unspecified env' M0 (t_762) := condExact_app2 rfl ced_73 ced_102
  have ced_106 : CondExact unspecified env' M0 (t_769) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_107 : CondExact unspecified env' M0 (t_770) := condExact_app2 rfl ced_106 (condExact_of_noRounding rfl)
  have ced_110 : CondExact unspecified env' M0 (t_777) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_111 : CondExact unspecified env' M0 (t_778) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_112 : CondExact unspecified env' M0 (t_779) := condExact_app1 rfl ced_111
  have ced_113 : CondExact unspecified env' M0 (t_780) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_114 : CondExact unspecified env' M0 (t_781) := condExact_app2 rfl ced_112 ced_113
  have ced_115 : CondExact unspecified env' M0 (t_782) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_116 : CondExact unspecified env' M0 (t_783) := condExact_app1 rfl ced_110
  have ced_117 : CondExact unspecified env' M0 (t_784) := condExact_app2 rfl ced_116 (condExact_of_noRounding rfl)
  have ced_118 : CondExact unspecified env' M0 (t_785) := condExact_app2 rfl ced_117 (condExact_of_noRounding rfl)
  have ced_119 : CondExact unspecified env' M0 (t_786) := condExact_app3 rfl ced_115 (condExact_of_noRounding rfl) ced_118
  have ced_120 : CondExact unspecified env' M0 (t_787) := condExact_app2 rfl ced_119 (condExact_of_noRounding rfl)
  have ced_121 : CondExact unspecified env' M0 (t_788) := condExact_app2 rfl ced_120 (condExact_of_noRounding rfl)
  have ced_122 : CondExact unspecified env' M0 (t_789) := condExact_app2 rfl ced_121 (condExact_of_noRounding rfl)
  have ced_123 : CondExact unspecified env' M0 (t_790) := condExact_app2 rfl ced_122 (condExact_of_noRounding rfl)
  have ced_124 : CondExact unspecified env' M0 (t_791) := condExact_app2 rfl ced_123 (condExact_of_noRounding rfl)
  have ced_125 : CondExact unspecified env' M0 (t_792) := condExact_app2 rfl ced_114 ced_124
  have ced_126 : CondExact unspecified env' M0 (t_793) := condExact_app2 rfl ced_125 (condExact_of_noRounding rfl)
  have ced_127 : CondExact unspecified env' M0 (t_794) := condExact_app2 rfl ced_126 (condExact_of_noRounding rfl)
  have ced_128 : CondExact unspecified env' M0 (t_795) := condExact_app2 rfl ced_127 (condExact_of_noRounding rfl)
  have ced_129 : CondExact unspecified env' M0 (t_796) := condExact_app2 rfl ced_107 ced_128
  have ced_130 : CondExact unspecified env' M0 (t_797) := condExact_app1 rfl ced_129
  have ced_131 : CondExact unspecified env' M0 (t_798) := condExact_app2 rfl ced_110 ced_7
  have ced_132 : CondExact unspecified env' M0 (t_799) := condExact_app2 rfl ced_131 (condExact_of_noRounding rfl)
  have ced_133 : CondExact unspecified env' M0 (t_800) := condExact_app2 rfl ced_130 ced_132
  have ced_134 : CondExact unspecified env' M0 (t_801) := condExact_app2 rfl ced_103 ced_133
  have ced_137 : CondExact unspecified env' M0 (t_802) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_7 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_138 : CondExact unspecified env' M0 (t_803) := condExact_app1 rfl ced_40
  have ced_139 : CondExact unspecified env' M0 (t_804) := condExact_app2 rfl ced_7 ced_47
  have ced_141 : CondExact unspecified env' M0 (t_805) := condExact_app2 rfl ced_139 (condExact_of_noRounding rfl)
  have ced_142 : CondExact unspecified env' M0 (t_806) := condExact_app2 rfl ced_138 ced_141
  have ced_143 : CondExact unspecified env' M0 (t_807) := condExact_app2 rfl ced_67 ced_142
  have ced_144 : CondExact unspecified env' M0 (t_808) := condExact_app2 rfl ced_80 ced_47
  have ced_145 : CondExact unspecified env' M0 (t_809) := condExact_app2 rfl ced_144 (condExact_of_noRounding rfl)
  have ced_146 : CondExact unspecified env' M0 (t_810) := condExact_app2 rfl ced_99 ced_145
  have ced_147 : CondExact unspecified env' M0 (t_811) := condExact_app2 rfl ced_143 ced_146
  have ced_148 : CondExact unspecified env' M0 (t_812) := condExact_app2 rfl ced_110 ced_47
  have ced_149 : CondExact unspecified env' M0 (t_813) := condExact_app2 rfl ced_148 (condExact_of_noRounding rfl)
  have ced_150 : CondExact unspecified env' M0 (t_814) := condExact_app2 rfl ced_130 ced_149
  have ced_151 : CondExact unspecified env' M0 (t_815) := condExact_app2 rfl ced_147 ced_150
  have ced_153 : CondExact unspecified env' M0 (t_816) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_47 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_154 : CondExact unspecified env' M0 (t_817) := condExact_app2 rfl ced_7 ced_80
  have ced_155 : CondExact unspecified env' M0 (t_818) := condExact_app2 rfl ced_154 (condExact_of_noRounding rfl)
  have ced_156 : CondExact unspecified env' M0 (t_819) := condExact_app2 rfl ced_138 ced_155
  have ced_157 : CondExact unspecified env' M0 (t_820) := condExact_app2 rfl ced_98 ced_156
  have ced_158 : CondExact unspecified env' M0 (t_821) := condExact_app2 rfl ced_47 ced_80
  have ced_159 : CondExact unspecified env' M0 (t_822) := condExact_app2 rfl ced_158 (condExact_of_noRounding rfl)
  have ced_160 : CondExact unspecified env' M0 (t_823) := condExact_app2 rfl ced_68 ced_159
  have ced_161 : CondExact unspecified env' M0 (t_824) := condExact_app2 rfl ced_157 ced_160
  have ced_162 : CondExact unspecified env' M0 (t_825) := condExact_app2 rfl ced_110 ced_80
  have ced_163 : CondExact unspecified env' M0 (t_826) := condExact_app2 rfl ced_162 (condExact_of_noRounding rfl)
  have ced_164 : CondExact unspecified env' M0 (t_827) := condExact_app2 rfl ced_130 ced_163
  have ced_165 : CondExact unspecified env' M0 (t_828) := condExact_app2 rfl ced_161 ced_164
  have ced_167 : CondExact unspecified env' M0 (t_829) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_80 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_168 : CondExact unspecified env' M0 (t_830) := condExact_app2 rfl ced_7 ced_110
  have ced_169 : CondExact unspecified env' M0 (t_831) := condExact_app2 rfl ced_168 (condExact_of_noRounding rfl)
  have ced_170 : CondExact unspecified env' M0 (t_832) := condExact_app2 rfl ced_138 ced_169
  have ced_171 : CondExact unspecified env' M0 (t_833) := condExact_app2 rfl ced_129 ced_170
  have ced_172 : CondExact unspecified env' M0 (t_834) := condExact_app2 rfl ced_47 ced_110
  have ced_173 : CondExact unspecified env' M0 (t_835) := condExact_app2 rfl ced_172 (condExact_of_noRounding rfl)
  have ced_174 : CondExact unspecified env' M0 (t_836) := condExact_app2 rfl ced_68 ced_173
  have ced_175 : CondExact unspecified env' M0 (t_837) := condExact_app2 rfl ced_171 ced_174
  have ced_176 : CondExact unspecified env' M0 (t_838) := condExact_app2 rfl ced_80 ced_110
  have ced_177 : CondExact unspecified env' M0 (t_839) := condExact_app2 rfl ced_176 (condExact_of_noRounding rfl)
  have ced_178 : CondExact unspecified env' M0 (t_840) := condExact_app2 rfl ced_99 ced_177
  have ced_179 : CondExact unspecified env' M0 (t_841) := condExact_app2 rfl ced_175 ced_178
  have ced_181 : CondExact unspecified env' M0 (t_842) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_110 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_183 : CondExact unspecified env' M0 (t_844) := condExact_app3 rfl ced_179 ced_181 (condExact_of_noRounding rfl)
  have ced_184 : CondExact unspecified env' M0 (t_845) := condExact_app3 rfl ced_165 ced_167 ced_183
  have ced_185 : CondExact unspecified env' M0 (t_846) := condExact_app3 rfl ced_151 ced_153 ced_184
  have ced_186 : CondExact unspecified env' M0 (t_847) := condExact_app3 rfl ced_134 ced_137 ced_185
  exact ced_186

private theorem exact_rd_4_holds {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) :
    ExactReadDef env 0 133 0 :=
  exactReadDef_of_condExact hruns hagree (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) fun t k => by
  let env' := envAt env0 rd_4.depth t k
  have hag' : EnvGlobalAgree env0 env' := (EnvGlobalAgree.refl env0).envAt rd_4.depth t k
  have _ := hag'
  have ced_2 : CondExact unspecified env' M0 (t_862) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_4 : CondExact unspecified env' M0 (t_863) := condExact_app2 rfl ced_2 (condExact_of_noRounding rfl)
  have ced_7 : CondExact unspecified env' M0 (t_870) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_9 : CondExact unspecified env' M0 (t_871) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_10 : CondExact unspecified env' M0 (t_872) := condExact_app1 rfl ced_9
  have ced_12 : CondExact unspecified env' M0 (t_873) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_13 : CondExact unspecified env' M0 (t_874) := condExact_app2 rfl ced_10 ced_12
  have ced_15 : CondExact unspecified env' M0 (t_875) := condExact_app2 rfl ced_7 (condExact_of_noRounding rfl)
  have ced_17 : CondExact unspecified env' M0 (t_876) := condExact_app1 rfl ced_7
  have ced_19 : CondExact unspecified env' M0 (t_877) := condExact_app2 rfl ced_17 (condExact_of_noRounding rfl)
  have ced_21 : CondExact unspecified env' M0 (t_878) := condExact_app2 rfl ced_19 (condExact_of_noRounding rfl)
  have ced_22 : CondExact unspecified env' M0 (t_879) := condExact_app3 rfl ced_15 (condExact_of_noRounding rfl) ced_21
  have ced_24 : CondExact unspecified env' M0 (t_880) := condExact_app2 rfl ced_22 (condExact_of_noRounding rfl)
  have ced_26 : CondExact unspecified env' M0 (t_881) := condExact_app2 rfl ced_24 (condExact_of_noRounding rfl)
  have ced_28 : CondExact unspecified env' M0 (t_882) := condExact_app2 rfl ced_26 (condExact_of_noRounding rfl)
  have ced_30 : CondExact unspecified env' M0 (t_883) := condExact_app2 rfl ced_28 (condExact_of_noRounding rfl)
  have ced_32 : CondExact unspecified env' M0 (t_884) := condExact_app2 rfl ced_30 (condExact_of_noRounding rfl)
  have ced_33 : CondExact unspecified env' M0 (t_885) := condExact_app2 rfl ced_13 ced_32
  have ced_35 : CondExact unspecified env' M0 (t_886) := condExact_app2 rfl ced_33 (condExact_of_noRounding rfl)
  have ced_37 : CondExact unspecified env' M0 (t_887) := condExact_app2 rfl ced_35 (condExact_of_noRounding rfl)
  have ced_39 : CondExact unspecified env' M0 (t_888) := condExact_app2 rfl ced_37 (condExact_of_noRounding rfl)
  have ced_40 : CondExact unspecified env' M0 (t_889) := condExact_app2 rfl ced_4 ced_39
  have ced_43 : CondExact unspecified env' M0 (t_896) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_44 : CondExact unspecified env' M0 (t_897) := condExact_app2 rfl ced_43 (condExact_of_noRounding rfl)
  have ced_47 : CondExact unspecified env' M0 (t_904) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_48 : CondExact unspecified env' M0 (t_905) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_49 : CondExact unspecified env' M0 (t_906) := condExact_app1 rfl ced_48
  have ced_50 : CondExact unspecified env' M0 (t_907) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_51 : CondExact unspecified env' M0 (t_908) := condExact_app2 rfl ced_49 ced_50
  have ced_52 : CondExact unspecified env' M0 (t_909) := condExact_app2 rfl ced_47 (condExact_of_noRounding rfl)
  have ced_53 : CondExact unspecified env' M0 (t_910) := condExact_app1 rfl ced_47
  have ced_54 : CondExact unspecified env' M0 (t_911) := condExact_app2 rfl ced_53 (condExact_of_noRounding rfl)
  have ced_55 : CondExact unspecified env' M0 (t_912) := condExact_app2 rfl ced_54 (condExact_of_noRounding rfl)
  have ced_56 : CondExact unspecified env' M0 (t_913) := condExact_app3 rfl ced_52 (condExact_of_noRounding rfl) ced_55
  have ced_57 : CondExact unspecified env' M0 (t_914) := condExact_app2 rfl ced_56 (condExact_of_noRounding rfl)
  have ced_58 : CondExact unspecified env' M0 (t_915) := condExact_app2 rfl ced_57 (condExact_of_noRounding rfl)
  have ced_59 : CondExact unspecified env' M0 (t_916) := condExact_app2 rfl ced_58 (condExact_of_noRounding rfl)
  have ced_61 : CondExact unspecified env' M0 (t_917) := condExact_app2 rfl ced_59 (condExact_of_noRounding rfl)
  have ced_62 : CondExact unspecified env' M0 (t_918) := condExact_app2 rfl ced_61 (condExact_of_noRounding rfl)
  have ced_63 : CondExact unspecified env' M0 (t_919) := condExact_app2 rfl ced_51 ced_62
  have ced_64 : CondExact unspecified env' M0 (t_920) := condExact_app2 rfl ced_63 (condExact_of_noRounding rfl)
  have ced_65 : CondExact unspecified env' M0 (t_921) := condExact_app2 rfl ced_64 (condExact_of_noRounding rfl)
  have ced_66 : CondExact unspecified env' M0 (t_922) := condExact_app2 rfl ced_65 (condExact_of_noRounding rfl)
  have ced_67 : CondExact unspecified env' M0 (t_923) := condExact_app2 rfl ced_44 ced_66
  have ced_68 : CondExact unspecified env' M0 (t_924) := condExact_app1 rfl ced_67
  have ced_69 : CondExact unspecified env' M0 (t_925) := condExact_app2 rfl ced_47 ced_7
  have ced_71 : CondExact unspecified env' M0 (t_926) := condExact_app2 rfl ced_69 (condExact_of_noRounding rfl)
  have ced_72 : CondExact unspecified env' M0 (t_927) := condExact_app2 rfl ced_68 ced_71
  have ced_73 : CondExact unspecified env' M0 (t_928) := condExact_app2 rfl ced_40 ced_72
  have ced_76 : CondExact unspecified env' M0 (t_935) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_77 : CondExact unspecified env' M0 (t_936) := condExact_app2 rfl ced_76 (condExact_of_noRounding rfl)
  have ced_80 : CondExact unspecified env' M0 (t_943) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_81 : CondExact unspecified env' M0 (t_944) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_82 : CondExact unspecified env' M0 (t_945) := condExact_app1 rfl ced_81
  have ced_83 : CondExact unspecified env' M0 (t_946) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_84 : CondExact unspecified env' M0 (t_947) := condExact_app2 rfl ced_82 ced_83
  have ced_85 : CondExact unspecified env' M0 (t_948) := condExact_app2 rfl ced_80 (condExact_of_noRounding rfl)
  have ced_86 : CondExact unspecified env' M0 (t_949) := condExact_app1 rfl ced_80
  have ced_87 : CondExact unspecified env' M0 (t_950) := condExact_app2 rfl ced_86 (condExact_of_noRounding rfl)
  have ced_88 : CondExact unspecified env' M0 (t_951) := condExact_app2 rfl ced_87 (condExact_of_noRounding rfl)
  have ced_89 : CondExact unspecified env' M0 (t_952) := condExact_app3 rfl ced_85 (condExact_of_noRounding rfl) ced_88
  have ced_90 : CondExact unspecified env' M0 (t_953) := condExact_app2 rfl ced_89 (condExact_of_noRounding rfl)
  have ced_91 : CondExact unspecified env' M0 (t_954) := condExact_app2 rfl ced_90 (condExact_of_noRounding rfl)
  have ced_92 : CondExact unspecified env' M0 (t_955) := condExact_app2 rfl ced_91 (condExact_of_noRounding rfl)
  have ced_93 : CondExact unspecified env' M0 (t_956) := condExact_app2 rfl ced_92 (condExact_of_noRounding rfl)
  have ced_94 : CondExact unspecified env' M0 (t_957) := condExact_app2 rfl ced_84 ced_93
  have ced_95 : CondExact unspecified env' M0 (t_958) := condExact_app2 rfl ced_94 (condExact_of_noRounding rfl)
  have ced_96 : CondExact unspecified env' M0 (t_959) := condExact_app2 rfl ced_95 (condExact_of_noRounding rfl)
  have ced_97 : CondExact unspecified env' M0 (t_960) := condExact_app2 rfl ced_96 (condExact_of_noRounding rfl)
  have ced_98 : CondExact unspecified env' M0 (t_961) := condExact_app2 rfl ced_77 ced_97
  have ced_99 : CondExact unspecified env' M0 (t_962) := condExact_app1 rfl ced_98
  have ced_100 : CondExact unspecified env' M0 (t_963) := condExact_app2 rfl ced_80 ced_7
  have ced_101 : CondExact unspecified env' M0 (t_964) := condExact_app2 rfl ced_100 (condExact_of_noRounding rfl)
  have ced_102 : CondExact unspecified env' M0 (t_965) := condExact_app2 rfl ced_99 ced_101
  have ced_103 : CondExact unspecified env' M0 (t_966) := condExact_app2 rfl ced_73 ced_102
  have ced_106 : CondExact unspecified env' M0 (t_973) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_107 : CondExact unspecified env' M0 (t_974) := condExact_app2 rfl ced_106 (condExact_of_noRounding rfl)
  have ced_110 : CondExact unspecified env' M0 (t_981) := condExact_app2 rfl (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_111 : CondExact unspecified env' M0 (t_982) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_112 : CondExact unspecified env' M0 (t_983) := condExact_app1 rfl ced_111
  have ced_113 : CondExact unspecified env' M0 (t_984) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_114 : CondExact unspecified env' M0 (t_985) := condExact_app2 rfl ced_112 ced_113
  have ced_115 : CondExact unspecified env' M0 (t_986) := condExact_app2 rfl ced_110 (condExact_of_noRounding rfl)
  have ced_116 : CondExact unspecified env' M0 (t_987) := condExact_app1 rfl ced_110
  have ced_117 : CondExact unspecified env' M0 (t_988) := condExact_app2 rfl ced_116 (condExact_of_noRounding rfl)
  have ced_118 : CondExact unspecified env' M0 (t_989) := condExact_app2 rfl ced_117 (condExact_of_noRounding rfl)
  have ced_119 : CondExact unspecified env' M0 (t_990) := condExact_app3 rfl ced_115 (condExact_of_noRounding rfl) ced_118
  have ced_120 : CondExact unspecified env' M0 (t_991) := condExact_app2 rfl ced_119 (condExact_of_noRounding rfl)
  have ced_121 : CondExact unspecified env' M0 (t_992) := condExact_app2 rfl ced_120 (condExact_of_noRounding rfl)
  have ced_122 : CondExact unspecified env' M0 (t_993) := condExact_app2 rfl ced_121 (condExact_of_noRounding rfl)
  have ced_123 : CondExact unspecified env' M0 (t_994) := condExact_app2 rfl ced_122 (condExact_of_noRounding rfl)
  have ced_124 : CondExact unspecified env' M0 (t_995) := condExact_app2 rfl ced_123 (condExact_of_noRounding rfl)
  have ced_125 : CondExact unspecified env' M0 (t_996) := condExact_app2 rfl ced_114 ced_124
  have ced_126 : CondExact unspecified env' M0 (t_997) := condExact_app2 rfl ced_125 (condExact_of_noRounding rfl)
  have ced_127 : CondExact unspecified env' M0 (t_998) := condExact_app2 rfl ced_126 (condExact_of_noRounding rfl)
  have ced_128 : CondExact unspecified env' M0 (t_999) := condExact_app2 rfl ced_127 (condExact_of_noRounding rfl)
  have ced_129 : CondExact unspecified env' M0 (t_1000) := condExact_app2 rfl ced_107 ced_128
  have ced_130 : CondExact unspecified env' M0 (t_1001) := condExact_app1 rfl ced_129
  have ced_131 : CondExact unspecified env' M0 (t_1002) := condExact_app2 rfl ced_110 ced_7
  have ced_132 : CondExact unspecified env' M0 (t_1003) := condExact_app2 rfl ced_131 (condExact_of_noRounding rfl)
  have ced_133 : CondExact unspecified env' M0 (t_1004) := condExact_app2 rfl ced_130 ced_132
  have ced_134 : CondExact unspecified env' M0 (t_1005) := condExact_app2 rfl ced_103 ced_133
  have ced_137 : CondExact unspecified env' M0 (t_1006) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_7 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_138 : CondExact unspecified env' M0 (t_1007) := condExact_app1 rfl ced_40
  have ced_139 : CondExact unspecified env' M0 (t_1008) := condExact_app2 rfl ced_7 ced_47
  have ced_141 : CondExact unspecified env' M0 (t_1009) := condExact_app2 rfl ced_139 (condExact_of_noRounding rfl)
  have ced_142 : CondExact unspecified env' M0 (t_1010) := condExact_app2 rfl ced_138 ced_141
  have ced_143 : CondExact unspecified env' M0 (t_1011) := condExact_app2 rfl ced_67 ced_142
  have ced_144 : CondExact unspecified env' M0 (t_1012) := condExact_app2 rfl ced_80 ced_47
  have ced_145 : CondExact unspecified env' M0 (t_1013) := condExact_app2 rfl ced_144 (condExact_of_noRounding rfl)
  have ced_146 : CondExact unspecified env' M0 (t_1014) := condExact_app2 rfl ced_99 ced_145
  have ced_147 : CondExact unspecified env' M0 (t_1015) := condExact_app2 rfl ced_143 ced_146
  have ced_148 : CondExact unspecified env' M0 (t_1016) := condExact_app2 rfl ced_110 ced_47
  have ced_149 : CondExact unspecified env' M0 (t_1017) := condExact_app2 rfl ced_148 (condExact_of_noRounding rfl)
  have ced_150 : CondExact unspecified env' M0 (t_1018) := condExact_app2 rfl ced_130 ced_149
  have ced_151 : CondExact unspecified env' M0 (t_1019) := condExact_app2 rfl ced_147 ced_150
  have ced_153 : CondExact unspecified env' M0 (t_1020) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_47 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_154 : CondExact unspecified env' M0 (t_1021) := condExact_app2 rfl ced_7 ced_80
  have ced_155 : CondExact unspecified env' M0 (t_1022) := condExact_app2 rfl ced_154 (condExact_of_noRounding rfl)
  have ced_156 : CondExact unspecified env' M0 (t_1023) := condExact_app2 rfl ced_138 ced_155
  have ced_157 : CondExact unspecified env' M0 (t_1024) := condExact_app2 rfl ced_98 ced_156
  have ced_158 : CondExact unspecified env' M0 (t_1025) := condExact_app2 rfl ced_47 ced_80
  have ced_159 : CondExact unspecified env' M0 (t_1026) := condExact_app2 rfl ced_158 (condExact_of_noRounding rfl)
  have ced_160 : CondExact unspecified env' M0 (t_1027) := condExact_app2 rfl ced_68 ced_159
  have ced_161 : CondExact unspecified env' M0 (t_1028) := condExact_app2 rfl ced_157 ced_160
  have ced_162 : CondExact unspecified env' M0 (t_1029) := condExact_app2 rfl ced_110 ced_80
  have ced_163 : CondExact unspecified env' M0 (t_1030) := condExact_app2 rfl ced_162 (condExact_of_noRounding rfl)
  have ced_164 : CondExact unspecified env' M0 (t_1031) := condExact_app2 rfl ced_130 ced_163
  have ced_165 : CondExact unspecified env' M0 (t_1032) := condExact_app2 rfl ced_161 ced_164
  have ced_167 : CondExact unspecified env' M0 (t_1033) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_80 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_168 : CondExact unspecified env' M0 (t_1034) := condExact_app2 rfl ced_7 ced_110
  have ced_169 : CondExact unspecified env' M0 (t_1035) := condExact_app2 rfl ced_168 (condExact_of_noRounding rfl)
  have ced_170 : CondExact unspecified env' M0 (t_1036) := condExact_app2 rfl ced_138 ced_169
  have ced_171 : CondExact unspecified env' M0 (t_1037) := condExact_app2 rfl ced_129 ced_170
  have ced_172 : CondExact unspecified env' M0 (t_1038) := condExact_app2 rfl ced_47 ced_110
  have ced_173 : CondExact unspecified env' M0 (t_1039) := condExact_app2 rfl ced_172 (condExact_of_noRounding rfl)
  have ced_174 : CondExact unspecified env' M0 (t_1040) := condExact_app2 rfl ced_68 ced_173
  have ced_175 : CondExact unspecified env' M0 (t_1041) := condExact_app2 rfl ced_171 ced_174
  have ced_176 : CondExact unspecified env' M0 (t_1042) := condExact_app2 rfl ced_80 ced_110
  have ced_177 : CondExact unspecified env' M0 (t_1043) := condExact_app2 rfl ced_176 (condExact_of_noRounding rfl)
  have ced_178 : CondExact unspecified env' M0 (t_1044) := condExact_app2 rfl ced_99 ced_177
  have ced_179 : CondExact unspecified env' M0 (t_1045) := condExact_app2 rfl ced_175 ced_178
  have ced_181 : CondExact unspecified env' M0 (t_1046) := condExact_app3_familyReadOf (exact_fd_0_holds hruns hag') rfl ced_110 (condExact_of_noRounding rfl) (condExact_of_noRounding rfl)
  have ced_183 : CondExact unspecified env' M0 (t_1048) := condExact_app3 rfl ced_179 ced_181 (condExact_of_noRounding rfl)
  have ced_184 : CondExact unspecified env' M0 (t_1049) := condExact_app3 rfl ced_165 ced_167 ced_183
  have ced_185 : CondExact unspecified env' M0 (t_1050) := condExact_app3 rfl ced_151 ced_153 ced_184
  have ced_186 : CondExact unspecified env' M0 (t_1051) := condExact_app3 rfl ced_134 ced_137 ced_185
  exact ced_186


private theorem ce_0_ok {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) : CondExact unspecified env M0 (t_1068) := (condExact_app2_readOf (exact_rd_0_holds hruns hagree) (condExact_of_noRounding rfl) (condExact_of_noRounding rfl))
private theorem ce_1_ok {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) : CondExact unspecified env M0 (t_1070) := (condExact_app2_readOf (exact_rd_1_holds hruns hagree) (condExact_of_noRounding rfl) (condExact_of_noRounding rfl))
private theorem ce_2_ok {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) : CondExact unspecified env M0 (t_1072) := (condExact_app2_readOf (exact_rd_2_holds hruns hagree) (condExact_of_noRounding rfl) (condExact_of_noRounding rfl))
private theorem ce_3_ok {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) : CondExact unspecified env M0 (t_1074) := (condExact_app2_readOf (exact_rd_3_holds hruns hagree) (condExact_of_noRounding rfl) (condExact_of_noRounding rfl))
private theorem ce_4_ok {unspecified : Unspecified ℝ} {env0 env : Var → Option (Val ℝ)} {M0 : Mem ℝ} (hruns : summary.DefsRun unspecified env0 M0) (hagree : EnvGlobalAgree env0 env) : CondExact unspecified env M0 (t_1075) := (condExact_app2_readOf (exact_rd_4_holds hruns hagree) (condExact_of_noRounding rfl) (condExact_of_noRounding rfl))

private theorem write_0_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env M0)
    : WriteDyEst.exact.Holds unspecified env M0 w_0.ptxValue := by
  intro v hv
  have hce : CondExact unspecified env M0 w_0.ptxValue := ce_0_ok hruns (EnvGlobalAgree.refl env)
  change w_0.ptxValue.readExp.evalVal env M0 = some v at hv
  rw [hce.1] at hv
  rw [hce.2, hv]

private theorem write_1_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env M0)
    : WriteDyEst.exact.Holds unspecified env M0 w_1.ptxValue := by
  intro v hv
  have hce : CondExact unspecified env M0 w_1.ptxValue := ce_1_ok hruns (EnvGlobalAgree.refl env)
  change w_1.ptxValue.readExp.evalVal env M0 = some v at hv
  rw [hce.1] at hv
  rw [hce.2, hv]

private theorem write_2_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env M0)
    : WriteDyEst.exact.Holds unspecified env M0 w_2.ptxValue := by
  intro v hv
  have hce : CondExact unspecified env M0 w_2.ptxValue := ce_2_ok hruns (EnvGlobalAgree.refl env)
  change w_2.ptxValue.readExp.evalVal env M0 = some v at hv
  rw [hce.1] at hv
  rw [hce.2, hv]

private theorem write_3_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env M0)
    : WriteDyEst.exact.Holds unspecified env M0 w_3.ptxValue := by
  intro v hv
  have hce : CondExact unspecified env M0 w_3.ptxValue := ce_3_ok hruns (EnvGlobalAgree.refl env)
  change w_3.ptxValue.readExp.evalVal env M0 = some v at hv
  rw [hce.1] at hv
  rw [hce.2, hv]

private theorem write_4_holds {unspecified : Unspecified ℝ} {env : Var → Option (Val ℝ)} {M0 : Mem ℝ}
    (hruns : summary.DefsRun unspecified env M0)
    : WriteDyEst.exact.Holds unspecified env M0 w_4.ptxValue := by
  intro v hv
  have hce : CondExact unspecified env M0 w_4.ptxValue := ce_4_ok hruns (EnvGlobalAgree.refl env)
  change w_4.ptxValue.readExp.evalVal env M0 = some v at hv
  rw [hce.1] at hv
  rw [hce.2, hv]

/-- End-to-end formal Numerics correctness: every global store of the kernel satisfies
its lowered specification tolerance under any ISA-compliant & TensorCore-compliant GPU model. -/
theorem write_fits : summary.WriteErrorsFit ℝ := by
  intro w hw
  simp only [summary, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨WriteDyEst.exact, List.Mem.head _, write_0_holds hruns⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨WriteDyEst.exact, List.Mem.head _, write_1_holds hruns⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨WriteDyEst.exact, List.Mem.head _, write_2_holds hruns⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨WriteDyEst.exact, List.Mem.head _, write_3_holds hruns⟩⟩
  · exact ⟨[WriteDyEst.exact], rfl, (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact (CheckTree.leaf_of checks_ok)), fun unspecified hisa _ env M0 hreads hparams htid hruns hdreads hguard => ⟨WriteDyEst.exact, List.Mem.head _, write_4_holds hruns⟩⟩

#print axioms write_fits

end DeepGEMM.transpose_fp32.«46ff26940f».Numerics
