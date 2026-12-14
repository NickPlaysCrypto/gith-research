import EdgeJoin0
import Far262
namespace GroupCutoff.Strategy.NextRatio
open Sweep Fast.Edge Beyond
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem end97 : Exact 97 262 := by
  have w : Wall 165 97 58 := advance (b := 164) (by decide) (by decide)
    alt164 (by decide)
    (seed (h := 182) Fast.Edge.z282 (by decide))
  exact close w (by decide) le_rfl
theorem end194 : Exact 194 524 := by
  have w : Wall 330 194 117 := advance (b := 329) (by decide) (by decide)
    (Sweep.w329 Fast.proved).1 (by decide)
    (seed (h := 368) Fast.Edge.z513 (by decide))
  exact close w (by decide) le_rfl
theorem end291 : Exact 291 786 := by
  have w : Wall 495 291 169 := advance (b := 494) (by decide) (by decide)
    (Sweep.w494 Fast.proved).1 (by decide)
    (seed (h := 540) Fast.Edge.z563 (by decide))
  exact close w (by decide) le_rfl
theorem end388 : Exact 388 1048 := by
  have w : Wall 660 388 222 := advance (b := 659) (by decide) (by decide)
    (Sweep.w659 Fast.proved).1 (by decide)
    (seed (h := 714) Fast.Edge.z607 (by decide))
  exact close w (by decide) le_rfl
theorem end398 : Exact 398 1075 := by
  have w : Wall 677 398 228 := advance (b := 676) (by decide) (by decide)
    (Sweep.w676 Fast.proved).1 (by decide)
    (seed (h := 733) Fast.Edge.z648 (by decide))
  exact close w (by decide) le_rfl
theorem end485 : Exact 485 1310 := by
  have w : Wall 825 485 278 := advance (b := 824) (by decide) (by decide)
    (Sweep.w824 Fast.proved).1 (by decide)
    (seed (h := 894) Fast.Edge.z669 (by decide))
  exact close w (by decide) le_rfl
theorem end495 : Exact 495 1337 := by
  have w : Wall 842 495 282 := advance (b := 841) (by decide) (by decide)
    (Sweep.w841 Fast.proved).1 (by decide)
    (seed (h := 909) Fast.Edge.z694 (by decide))
  exact close w (by decide) le_rfl
theorem end582 : Exact 582 1572 := by
  have w : Wall 990 582 329 := advance (b := 989) (by decide) (by decide)
    (pathWall (s := 315) (b := 989) (D := 582) [1302] (by decide +kernel)) (by decide)
    (seed (h := 1064) Fast.Edge.z711 (by decide))
  exact close w (by decide) le_rfl
theorem end592 : Exact 592 1599 := by
  have w : Wall 1007 592 336 := advance (b := 1006) (by decide) (by decide)
    (pathWall (s := 320) (b := 1006) (D := 592) [1324] (by decide +kernel)) (by decide)
    (seed (h := 1085) Fast.Edge.z719 (by decide))
  exact close w (by decide) le_rfl
theorem end679 : Exact 679 1834 := route (q := 295) (ks := [1537]) (by decide +kernel)
theorem end689 : Exact 689 1861 := route (q := 299) (ks := []) (by decide +kernel)
def additional : List (ℕ × ℕ) := [(97, 262), (194, 524), (291, 786), (388, 1048), (398, 1075), (485, 1310), (495, 1337), (582, 1572), (592, 1599), (679, 1834), (689, 1861)]

theorem covered : Compact.AllExact additional :=
  (Compact.push end97 (Compact.push end194 (Compact.push end291 (Compact.push end388 (Compact.push end398 (Compact.push end485 (Compact.push end495 (Compact.push end582 (Compact.push end592 (Compact.push end679 (Compact.push end689 Compact.empty)))))))))))

theorem classified :
    (((List.range 690).filter fun d => decide (2701*d < 1000*NextRatio.horizon d)).map
      fun d => (d,NextRatio.horizon d)) = additional := by
  decide +kernel

/-- Through the first difficult multiple of 262/97, including equality. -/
theorem inclusive262 (d n : ℕ) (hn : d < n) (ratio : 97*n ≤ 262*d) : Exact d n := by
  by_cases large : 690 ≤ d
  · exact optimal (NextRatio.far d n large hn ratio)
  by_cases old : 1000*n ≤ 2701*d
  · exact Beyond.inclusive2701 d n hn old
  have eq : n = NextRatio.horizon d := by unfold NextRatio.horizon; omega
  apply covered (d,n)
  rw [← NextRatio.classified]
  exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    decide_eq_true (by omega)⟩,by rw [eq]⟩

end GroupCutoff.Strategy.NextRatio
