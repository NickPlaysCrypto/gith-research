import Screen269
import CompactFinish
namespace GroupCutoff.Strategy.Compact
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def AllExact (xs : List (ℕ × ℕ)) := ∀ x ∈ xs, Exact x.1 x.2
theorem empty : AllExact [] := by simp [AllExact]
theorem push {xs : List (ℕ × ℕ)} {d n : ℕ} (p : Exact d n) (a : AllExact xs) :
    AllExact ((d,n)::xs) := by
  intro z hz
  rcases List.mem_cons.mp hz with e|e
  · subst z; exact p
  · exact a _ e
theorem solved : AllExact closed := (push exact_16_43 (push exact_19_51 (push exact_22_59 (push exact_25_67 (push exact_28_75 (push exact_29_78 (push exact_31_83 (push exact_32_86 (push exact_34_91 (push exact_35_94 (push exact_37_99 (push exact_38_102 (push exact_40_107 (push exact_41_110 (push exact_43_115 (push exact_44_118 (push exact_45_121 (push exact_46_123 (push exact_47_126 (push exact_48_129 (push exact_49_131 (push exact_50_134 (push exact_51_137 (push exact_52_139 (push exact_53_142 (push exact_54_145 (push exact_56_150 (push exact_57_153 (push exact_58_156 (push exact_59_158 (push exact_60_161 (push exact_61_164 (push exact_62_166 (push exact_63_169 (push exact_64_172 (push exact_65_174 (push exact_66_177 (push exact_67_180 (push exact_68_182 (push exact_69_185 (push exact_70_188 (push exact_72_193 (push exact_73_196 (push exact_74_199 (push exact_75_201 (push exact_76_204 (push exact_77_207 (push exact_78_209 (push exact_79_212 (push exact_80_215 (push exact_82_220 (push exact_83_223 (push exact_85_228 (push exact_86_231 (push exact_87_234 (push exact_88_236 (push exact_89_239 (push exact_90_242 (push exact_91_244 (push exact_92_247 (push exact_93_250 (push exact_94_252 (push exact_95_255 (push exact_96_258 (push exact_97_260 (push exact_98_263 (push exact_99_266 (push exact_100_269 (push exact_101_271 (push exact_102_274 (push exact_103_277 (push exact_104_279 (push exact_105_282 (push exact_106_285 (push exact_107_287 (push exact_108_290 (push exact_109_293 (push exact_110_295 (push exact_111_298 (push exact_112_301 (push exact_113_303 (push exact_114_306 (push exact_115_309 (push exact_116_312 (push exact_117_314 (push exact_118_317 (push exact_119_320 (push exact_120_322 (push exact_121_325 (push exact_122_328 (push exact_123_330 (push exact_124_333 (push exact_125_336 (push exact_127_341 (push exact_128_344 (push exact_129_347 (push exact_130_349 (push exact_131_352 (push exact_132_355 (push exact_133_357 (push exact_134_360 (push exact_135_363 (push exact_137_368 (push exact_138_371 (push exact_140_376 (push exact_141_379 (push exact_143_384 (push exact_144_387 (push exact_145_390 (push exact_147_395 (push exact_148_398 (push exact_150_403 (push exact_151_406 (push exact_153_411 (push exact_154_414 (push exact_157_422 (push exact_158_425 (push exact_160_430 (push exact_161_433 (push exact_163_438 (push exact_164_441 (push exact_167_449 (push exact_170_457 (push exact_173_465 (push exact_174_468 (push exact_177_476 (push exact_180_484 (push exact_183_492 (push exact_187_503 (push exact_190_511 (push exact_200_538 empty)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem strict (d n : ℕ) (hd : 0 < d) (hn : d < n) (h : 171*n < 460*d) : Exact d n := by
  by_cases mem : (d,n) ∈ exceptions
  · apply solved (d,n)
    rw [← covers]
    exact List.mem_filter.mpr ⟨mem,decide_eq_true h⟩
  · exact upto270 d n hd hn (by omega) mem

theorem inclusive_269 (d n : ℕ) (hd : 0 < d) (hn : d < n)
    (h : 100*n ≤ 269*d) : Exact d n := strict d n hd hn (by omega)
#print axioms strict
#print axioms inclusive_269
end GroupCutoff.Strategy.Compact
