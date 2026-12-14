import Needed
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w2 (_z : Premises) : Frame 2 2 1 1 := by
  have lo : Wall 2 2 1 := advance (b := 1) (by decide) (by decide) initial.2.1 (by decide) (seed (h := 0) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 2 3 1 := advance (b := 1) (by decide) (by decide) (weaken (E := 3) initial.2.1 (by decide)) (by decide) (seed (h := 0) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 1) initial.2.2 lo hi (by decide)

theorem w3 (z : Premises) : Frame 3 2 1 1 := by
  have lo : Wall 3 2 1 := advance (b := 2) (by decide) (by decide) (w2 z).1 (by decide) (seed (h := 1) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 3 3 1 := advance (b := 2) (by decide) (by decide) (w2 z).2.1 (by decide) (seed (h := 0) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 2) (w2 z).2.2 lo hi (by decide)

theorem w4 (z : Premises) : Frame 4 3 1 1 := by
  have lo : Wall 4 3 1 := advance (b := 3) (by decide) (by decide) (w3 z).2.1 (by decide) (seed (h := 1) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 4 4 1 := advance (b := 3) (by decide) (by decide) (weaken (E := 4) (w3 z).2.1 (by decide)) (by decide) (seed (h := 0) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 3) (w3 z).2.2 lo hi (by decide)

theorem w5 (z : Premises) : Frame 5 3 1 1 := by
  have lo : Wall 5 3 1 := advance (b := 4) (by decide) (by decide) (w4 z).1 (by decide) (seed (h := 2) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 5 4 1 := advance (b := 4) (by decide) (by decide) (w4 z).2.1 (by decide) (seed (h := 1) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 4) (w4 z).2.2 lo hi (by decide)

theorem w6 (z : Premises) : Frame 6 4 1 1 := by
  have lo : Wall 6 4 1 := advance (b := 5) (by decide) (by decide) (w5 z).2.1 (by decide) (seed (h := 2) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 6 5 1 := advance (b := 5) (by decide) (by decide) (weaken (E := 5) (w5 z).2.1 (by decide)) (by decide) (seed (h := 1) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 5) (w5 z).2.2 lo hi (by decide)

theorem w7 (z : Premises) : Frame 7 5 1 1 := by
  have lo : Wall 7 5 1 := advance (b := 6) (by decide) (by decide) (w6 z).2.1 (by decide) (seed (h := 2) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 7 6 1 := advance (b := 6) (by decide) (by decide) (weaken (E := 6) (w6 z).2.1 (by decide)) (by decide) (seed (h := 1) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 6) (w6 z).2.2 lo hi (by decide)

theorem w8 (z : Premises) : Frame 8 5 1 1 := by
  have lo : Wall 8 5 1 := advance (b := 7) (by decide) (by decide) (w7 z).1 (by decide) (seed (h := 3) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 8 6 1 := advance (b := 7) (by decide) (by decide) (w7 z).2.1 (by decide) (seed (h := 2) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 7) (w7 z).2.2 lo hi (by decide)

theorem w9 (z : Premises) : Frame 9 6 1 1 := by
  have lo : Wall 9 6 1 := advance (b := 8) (by decide) (by decide) (w8 z).2.1 (by decide) (seed (h := 3) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 9 7 1 := advance (b := 8) (by decide) (by decide) (weaken (E := 7) (w8 z).2.1 (by decide)) (by decide) (seed (h := 2) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 8) (w8 z).2.2 lo hi (by decide)

theorem w10 (z : Premises) : Frame 10 6 2 1 := by
  have lo : Wall 10 6 2 := advance (b := 9) (by decide) (by decide) (w9 z).1 (by decide) (seed (h := 6) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 10 7 1 := advance (b := 9) (by decide) (by decide) (w9 z).2.1 (by decide) (seed (h := 3) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 9) (w9 z).2.2 lo hi (by decide)

theorem w11 (z : Premises) : Frame 11 7 2 1 := by
  have lo : Wall 11 7 2 := advance (b := 10) (by decide) (by decide) (w10 z).2.1 (by decide) (seed (h := 6) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 11 8 1 := advance (b := 10) (by decide) (by decide) (weaken (E := 8) (w10 z).2.1 (by decide)) (by decide) (seed (h := 3) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 10) (w10 z).2.2 lo hi (by decide)

theorem w12 (z : Premises) : Frame 12 8 2 1 := by
  have lo : Wall 12 8 2 := advance (b := 11) (by decide) (by decide) (w11 z).2.1 (by decide) (seed (h := 6) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 12 9 1 := advance (b := 11) (by decide) (by decide) (weaken (E := 9) (w11 z).2.1 (by decide)) (by decide) (seed (h := 3) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 11) (w11 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
