import Band12
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w13 (z : Premises) : Frame 13 8 3 2 := by
  have lo : Wall 13 8 3 := advance (b := 12) (by decide) (by decide) (w12 z).1 (by decide) (seed (h := 9) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 13 9 2 := advance (b := 12) (by decide) (by decide) (w12 z).2.1 (by decide) (seed (h := 6) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 12) (w12 z).2.2 lo hi (by decide)

theorem w14 (z : Premises) : Frame 14 9 2 2 := by
  have lo : Wall 14 9 2 := advance (b := 13) (by decide) (by decide) (w13 z).2.1 (by decide) (seed (h := 7) (Profile.pathBad 0 [12] (by decide +kernel)) (by decide))
  have hi : Wall 14 10 2 := advance (b := 13) (by decide) (by decide) (weaken (E := 10) (w13 z).2.1 (by decide)) (by decide) (seed (h := 6) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 13) (w13 z).2.2 lo hi (by decide)

theorem w15 (z : Premises) : Frame 15 9 4 2 := by
  have lo : Wall 15 9 4 := advance (b := 14) (by decide) (by decide) (w14 z).1 (by decide) (seed (h := 12) (Profile.pathBad 0 [17] (by decide +kernel)) (by decide))
  have hi : Wall 15 10 2 := advance (b := 14) (by decide) (by decide) (w14 z).2.1 (by decide) (seed (h := 7) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 14) (w14 z).2.2 lo hi (by decide)

theorem w16 (z : Premises) : Frame 16 10 3 2 := by
  have lo : Wall 16 10 3 := advance (b := 15) (by decide) (by decide) (w15 z).2.1 (by decide) (seed (h := 10) (Profile.pathBad 0 [16] (by decide +kernel)) (by decide))
  have hi : Wall 16 11 2 := advance (b := 15) (by decide) (by decide) (weaken (E := 11) (w15 z).2.1 (by decide)) (by decide) (seed (h := 7) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 15) (w15 z).2.2 lo hi (by decide)

theorem w17 (z : Premises) : Frame 17 10 5 3 := by
  have lo : Wall 17 10 5 := advance (b := 16) (by decide) (by decide) (w16 z).1 (by decide) (seed (h := 15) (z.1.1.1.1.1.1.1.1) (by decide))
  have hi : Wall 17 11 3 := advance (b := 16) (by decide) (by decide) (w16 z).2.1 (by decide) (seed (h := 10) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 16) (w16 z).2.2 lo hi (by decide)

theorem w18 (z : Premises) : Frame 18 11 4 3 := by
  have lo : Wall 18 11 4 := advance (b := 17) (by decide) (by decide) (w17 z).2.1 (by decide) (seed (h := 13) (Profile.pathBad 0 [19, 17] (by decide +kernel)) (by decide))
  have hi : Wall 18 12 3 := advance (b := 17) (by decide) (by decide) (weaken (E := 12) (w17 z).2.1 (by decide)) (by decide) (seed (h := 10) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 17) (w17 z).2.2 lo hi (by decide)

theorem w19 (z : Premises) : Frame 19 12 4 3 := by
  have lo : Wall 19 12 4 := advance (b := 18) (by decide) (by decide) (w18 z).2.1 (by decide) (seed (h := 13) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 19 13 3 := advance (b := 18) (by decide) (by decide) (weaken (E := 13) (w18 z).2.1 (by decide)) (by decide) (seed (h := 10) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 18) (w18 z).2.2 lo hi (by decide)

theorem w20 (z : Premises) : Frame 20 12 7 4 := by
  have lo : Wall 20 12 7 := advance (b := 19) (by decide) (by decide) (w19 z).1 (by decide) (seed (h := 20) (Profile.pathBad 0 [25, 23, 21, 20] (by decide +kernel)) (by decide))
  have hi : Wall 20 13 4 := advance (b := 19) (by decide) (by decide) (w19 z).2.1 (by decide) (seed (h := 13) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 19) (w19 z).2.2 lo hi (by decide)

theorem w21 (z : Premises) : Frame 21 13 5 3 := by
  have lo : Wall 21 13 5 := advance (b := 20) (by decide) (by decide) (w20 z).2.1 (by decide) (seed (h := 16) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 21 14 3 := advance (b := 20) (by decide) (by decide) (weaken (E := 14) (w20 z).2.1 (by decide)) (by decide) (seed (h := 11) (Profile.pathBad 0 [20] (by decide +kernel)) (by decide))
  exact extend (b := 20) (w20 z).2.2 lo hi (by decide)

theorem w22 (z : Premises) : Frame 22 13 8 4 := by
  have lo : Wall 22 13 8 := advance (b := 21) (by decide) (by decide) (w21 z).1 (by decide) (seed (h := 23) (z.1.1.1.1.1.1.1.2) (by decide))
  have hi : Wall 22 14 4 := advance (b := 21) (by decide) (by decide) (w21 z).2.1 (by decide) (seed (h := 14) (Profile.pathBad 0 [22, 19, 17] (by decide +kernel)) (by decide))
  exact extend (b := 21) (w21 z).2.2 lo hi (by decide)

theorem w23 (z : Premises) : Frame 23 14 7 4 := by
  have lo : Wall 23 14 7 := advance (b := 22) (by decide) (by decide) (w22 z).2.1 (by decide) (seed (h := 21) (Profile.pathBad 0 [28] (by decide +kernel)) (by decide))
  have hi : Wall 23 15 4 := advance (b := 22) (by decide) (by decide) (weaken (E := 15) (w22 z).2.1 (by decide)) (by decide) (seed (h := 14) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 22) (w22 z).2.2 lo hi (by decide)

theorem w24 (z : Premises) : Frame 24 15 5 4 := by
  have lo : Wall 24 15 5 := advance (b := 23) (by decide) (by decide) (w23 z).2.1 (by decide) (seed (h := 17) (Profile.pathBad 0 [26] (by decide +kernel)) (by decide))
  have hi : Wall 24 16 4 := advance (b := 23) (by decide) (by decide) (weaken (E := 16) (w23 z).2.1 (by decide)) (by decide) (seed (h := 14) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 23) (w23 z).2.2 lo hi (by decide)

theorem w25 (z : Premises) : Frame 25 15 8 5 := by
  have lo : Wall 25 15 8 := advance (b := 24) (by decide) (by decide) (w24 z).1 (by decide) (seed (h := 24) (Compact.p15) (by decide))
  have hi : Wall 25 16 5 := advance (b := 24) (by decide) (by decide) (w24 z).2.1 (by decide) (seed (h := 17) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 24) (w24 z).2.2 lo hi (by decide)

theorem w26 (z : Premises) : Frame 26 16 7 5 := by
  have lo : Wall 26 16 7 := advance (b := 25) (by decide) (by decide) (w25 z).2.1 (by decide) (seed (h := 22) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 26 17 5 := advance (b := 25) (by decide) (by decide) (weaken (E := 17) (w25 z).2.1 (by decide)) (by decide) (seed (h := 17) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 25) (w25 z).2.2 lo hi (by decide)

theorem w27 (z : Premises) : Frame 27 16 9 6 := by
  have lo : Wall 27 16 9 := advance (b := 26) (by decide) (by decide) (w26 z).1 (by decide) (seed (h := 27) (Compact.p228) (by decide))
  have hi : Wall 27 17 6 := advance (b := 26) (by decide) (by decide) (w26 z).2.1 (by decide) (seed (h := 20) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 26) (w26 z).2.2 lo hi (by decide)

theorem w28 (z : Premises) : Frame 28 17 9 5 := by
  have lo : Wall 28 17 9 := advance (b := 27) (by decide) (by decide) (w27 z).2.1 (by decide) (seed (h := 27) (Profile.pathBad 0 [35] (by decide +kernel)) (by decide))
  have hi : Wall 28 18 5 := advance (b := 27) (by decide) (by decide) (weaken (E := 18) (w27 z).2.1 (by decide)) (by decide) (seed (h := 18) (Profile.pathBad 0 [29, 26] (by decide +kernel)) (by decide))
  exact extend (b := 27) (w27 z).2.2 lo hi (by decide)

theorem w29 (z : Premises) : Frame 29 18 7 5 := by
  have lo : Wall 29 18 7 := advance (b := 28) (by decide) (by decide) (w28 z).2.1 (by decide) (seed (h := 23) (Profile.pathBad 0 [33] (by decide +kernel)) (by decide))
  have hi : Wall 29 19 5 := advance (b := 28) (by decide) (by decide) (weaken (E := 19) (w28 z).2.1 (by decide)) (by decide) (seed (h := 18) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 28) (w28 z).2.2 lo hi (by decide)

theorem w30 (z : Premises) : Frame 30 18 10 7 := by
  have lo : Wall 30 18 10 := advance (b := 29) (by decide) (by decide) (w29 z).1 (by decide) (seed (h := 30) (Small.p22) (by decide))
  have hi : Wall 30 19 7 := advance (b := 29) (by decide) (by decide) (w29 z).2.1 (by decide) (seed (h := 23) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 29) (w29 z).2.2 lo hi (by decide)

theorem w31 (z : Premises) : Frame 31 19 9 6 := by
  have lo : Wall 31 19 9 := advance (b := 30) (by decide) (by decide) (w30 z).2.1 (by decide) (seed (h := 28) (Profile.cap (by decide +kernel)) (by decide))
  have hi : Wall 31 20 6 := advance (b := 30) (by decide) (by decide) (weaken (E := 20) (w30 z).2.1 (by decide)) (by decide) (seed (h := 21) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 30) (w30 z).2.2 lo hi (by decide)

theorem w32 (z : Premises) : Frame 32 19 11 7 := by
  have lo : Wall 32 19 11 := advance (b := 31) (by decide) (by decide) (w31 z).1 (by decide) (seed (h := 33) (Small.p40) (by decide))
  have hi : Wall 32 20 7 := advance (b := 31) (by decide) (by decide) (w31 z).2.1 (by decide) (seed (h := 24) (Profile.pathBad 0 [36, 33] (by decide +kernel)) (by decide))
  exact extend (b := 31) (w31 z).2.2 lo hi (by decide)

theorem w33 (z : Premises) : Frame 33 20 11 7 := by
  have lo : Wall 33 20 11 := advance (b := 32) (by decide) (by decide) (w32 z).2.1 (by decide) (seed (h := 33) (Profile.pathBad 0 [42, 40] (by decide +kernel)) (by decide))
  have hi : Wall 33 21 7 := advance (b := 32) (by decide) (by decide) (weaken (E := 21) (w32 z).2.1 (by decide)) (by decide) (seed (h := 24) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 32) (w32 z).2.2 lo hi (by decide)

theorem w34 (z : Premises) : Frame 34 20 12 9 := by
  have lo : Wall 34 20 12 := advance (b := 33) (by decide) (by decide) (w33 z).1 (by decide) (seed (h := 36) (More.z95) (by decide))
  have hi : Wall 34 21 9 := advance (b := 33) (by decide) (by decide) (w33 z).2.1 (by decide) (seed (h := 29) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 33) (w33 z).2.2 lo hi (by decide)

theorem w35 (z : Premises) : Frame 35 21 11 8 := by
  have lo : Wall 35 21 11 := advance (b := 34) (by decide) (by decide) (w34 z).2.1 (by decide) (seed (h := 34) (More.z116) (by decide))
  have hi : Wall 35 22 8 := advance (b := 34) (by decide) (by decide) (weaken (E := 22) (w34 z).2.1 (by decide)) (by decide) (seed (h := 27) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 34) (w34 z).2.2 lo hi (by decide)

theorem w36 (z : Premises) : Frame 36 22 10 7 := by
  have lo : Wall 36 22 10 := advance (b := 35) (by decide) (by decide) (w35 z).2.1 (by decide) (seed (h := 32) (Profile.pathBad 0 [44] (by decide +kernel)) (by decide))
  have hi : Wall 36 23 7 := advance (b := 35) (by decide) (by decide) (weaken (E := 23) (w35 z).2.1 (by decide)) (by decide) (seed (h := 25) (Profile.pathBad 0 [40] (by decide +kernel)) (by decide))
  exact extend (b := 35) (w35 z).2.2 lo hi (by decide)

theorem w37 (z : Premises) : Frame 37 22 12 9 := by
  have lo : Wall 37 22 12 := advance (b := 36) (by decide) (by decide) (w36 z).1 (by decide) (seed (h := 37) (More.z121) (by decide))
  have hi : Wall 37 23 9 := advance (b := 36) (by decide) (by decide) (w36 z).2.1 (by decide) (seed (h := 30) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 36) (w36 z).2.2 lo hi (by decide)

theorem w38 (z : Premises) : Frame 38 23 12 8 := by
  have lo : Wall 38 23 12 := advance (b := 37) (by decide) (by decide) (w37 z).2.1 (by decide) (seed (h := 37) (Profile.pathBad 0 [48] (by decide +kernel)) (by decide))
  have hi : Wall 38 24 8 := advance (b := 37) (by decide) (by decide) (weaken (E := 24) (w37 z).2.1 (by decide)) (by decide) (seed (h := 28) (Profile.pathBad 0 [43] (by decide +kernel)) (by decide))
  exact extend (b := 37) (w37 z).2.2 lo hi (by decide)

theorem w39 (z : Premises) : Frame 39 23 14 10 := by
  have lo : Wall 39 23 14 := advance (b := 38) (by decide) (by decide) (w38 z).1 (by decide) (seed (h := 42) (More.z168) (by decide))
  have hi : Wall 39 24 10 := advance (b := 38) (by decide) (by decide) (w38 z).2.1 (by decide) (seed (h := 33) (Profile.pathBad 0 [46, 44] (by decide +kernel)) (by decide))
  exact extend (b := 38) (w38 z).2.2 lo hi (by decide)

theorem w40 (z : Premises) : Frame 40 24 13 9 := by
  have lo : Wall 40 24 13 := advance (b := 39) (by decide) (by decide) (w39 z).2.1 (by decide) (seed (h := 40) (Small.p75) (by decide))
  have hi : Wall 40 25 9 := advance (b := 39) (by decide) (by decide) (weaken (E := 25) (w39 z).2.1 (by decide)) (by decide) (seed (h := 31) (Profile.pathBad 0 [46] (by decide +kernel)) (by decide))
  exact extend (b := 39) (w39 z).2.2 lo hi (by decide)

theorem w41 (z : Premises) : Frame 41 25 12 9 := by
  have lo : Wall 41 25 12 := advance (b := 40) (by decide) (by decide) (w40 z).2.1 (by decide) (seed (h := 38) (Profile.pathBad 0 [51] (by decide +kernel)) (by decide))
  have hi : Wall 41 26 9 := advance (b := 40) (by decide) (by decide) (weaken (E := 26) (w40 z).2.1 (by decide)) (by decide) (seed (h := 31) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 40) (w40 z).2.2 lo hi (by decide)

theorem w42 (z : Premises) : Frame 42 25 14 10 := by
  have lo : Wall 42 25 14 := advance (b := 41) (by decide) (by decide) (w41 z).1 (by decide) (seed (h := 43) (Small.p111) (by decide))
  have hi : Wall 42 26 10 := advance (b := 41) (by decide) (by decide) (w41 z).2.1 (by decide) (seed (h := 34) (Profile.pathBad 0 [49, 46, 44] (by decide +kernel)) (by decide))
  exact extend (b := 41) (w41 z).2.2 lo hi (by decide)

theorem w43 (z : Premises) : Frame 43 26 14 10 := by
  have lo : Wall 43 26 14 := advance (b := 42) (by decide) (by decide) (w42 z).2.1 (by decide) (seed (h := 43) (Small.p137) (by decide))
  have hi : Wall 43 27 10 := advance (b := 42) (by decide) (by decide) (weaken (E := 27) (w42 z).2.1 (by decide)) (by decide) (seed (h := 34) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 42) (w42 z).2.2 lo hi (by decide)

theorem w44 (z : Premises) : Frame 44 26 16 12 := by
  have lo : Wall 44 26 16 := advance (b := 43) (by decide) (by decide) (w43 z).1 (by decide) (seed (h := 48) (More.z236) (by decide))
  have hi : Wall 44 27 12 := advance (b := 43) (by decide) (by decide) (w43 z).2.1 (by decide) (seed (h := 39) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 43) (w43 z).2.2 lo hi (by decide)

theorem w45 (z : Premises) : Frame 45 27 14 11 := by
  have lo : Wall 45 27 14 := advance (b := 44) (by decide) (by decide) (w44 z).2.1 (by decide) (seed (h := 44) (More.z527) (by decide))
  have hi : Wall 45 28 11 := advance (b := 44) (by decide) (by decide) (weaken (E := 28) (w44 z).2.1 (by decide)) (by decide) (seed (h := 37) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 44) (w44 z).2.2 lo hi (by decide)

theorem w46 (z : Premises) : Frame 46 28 14 10 := by
  have lo : Wall 46 28 14 := advance (b := 45) (by decide) (by decide) (w45 z).2.1 (by decide) (seed (h := 44) (Profile.pathBad 0 [58] (by decide +kernel)) (by decide))
  have hi : Wall 46 29 10 := advance (b := 45) (by decide) (by decide) (weaken (E := 29) (w45 z).2.1 (by decide)) (by decide) (seed (h := 35) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 45) (w45 z).2.2 lo hi (by decide)

theorem w47 (z : Premises) : Frame 47 28 16 12 := by
  have lo : Wall 47 28 16 := advance (b := 46) (by decide) (by decide) (w46 z).1 (by decide) (seed (h := 49) (Small.p217) (by decide))
  have hi : Wall 47 29 12 := advance (b := 46) (by decide) (by decide) (w46 z).2.1 (by decide) (seed (h := 40) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 46) (w46 z).2.2 lo hi (by decide)

theorem w48 (z : Premises) : Frame 48 29 14 11 := by
  have lo : Wall 48 29 14 := advance (b := 47) (by decide) (by decide) (w47 z).2.1 (by decide) (seed (h := 45) (More.z529) (by decide))
  have hi : Wall 48 30 11 := advance (b := 47) (by decide) (by decide) (weaken (E := 30) (w47 z).2.1 (by decide)) (by decide) (seed (h := 38) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 47) (w47 z).2.2 lo hi (by decide)

theorem w49 (z : Premises) : Frame 49 29 17 14 := by
  have lo : Wall 49 29 17 := advance (b := 48) (by decide) (by decide) (w48 z).1 (by decide) (seed (h := 52) (Compact.p2490) (by decide))
  have hi : Wall 49 30 14 := advance (b := 48) (by decide) (by decide) (w48 z).2.1 (by decide) (seed (h := 45) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 48) (w48 z).2.2 lo hi (by decide)

theorem w50 (z : Premises) : Frame 50 30 16 13 := by
  have lo : Wall 50 30 16 := advance (b := 49) (by decide) (by decide) (w49 z).2.1 (by decide) (seed (h := 50) (More.z1346) (by decide))
  have hi : Wall 50 31 13 := advance (b := 49) (by decide) (by decide) (weaken (E := 31) (w49 z).2.1 (by decide)) (by decide) (seed (h := 43) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 49) (w49 z).2.2 lo hi (by decide)

theorem w51 (z : Premises) : Frame 51 30 18 15 := by
  have lo : Wall 51 30 18 := advance (b := 50) (by decide) (by decide) (w50 z).1 (by decide) (seed (h := 55) (More.z1365) (by decide))
  have hi : Wall 51 31 15 := advance (b := 50) (by decide) (by decide) (w50 z).2.1 (by decide) (seed (h := 48) (Profile.pathBad 0 [64] (by decide +kernel)) (by decide))
  exact extend (b := 50) (w50 z).2.2 lo hi (by decide)

theorem w52 (z : Premises) : Frame 52 31 17 14 := by
  have lo : Wall 52 31 17 := advance (b := 51) (by decide) (by decide) (w51 z).2.1 (by decide) (seed (h := 53) (Small.p358) (by decide))
  have hi : Wall 52 32 14 := advance (b := 51) (by decide) (by decide) (weaken (E := 32) (w51 z).2.1 (by decide)) (by decide) (seed (h := 46) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 51) (w51 z).2.2 lo hi (by decide)

theorem w53 (z : Premises) : Frame 53 32 17 13 := by
  have lo : Wall 53 32 17 := advance (b := 52) (by decide) (by decide) (w52 z).2.1 (by decide) (seed (h := 53) (Profile.pathBad 0 [68, 66] (by decide +kernel)) (by decide))
  have hi : Wall 53 33 13 := advance (b := 52) (by decide) (by decide) (weaken (E := 33) (w52 z).2.1 (by decide)) (by decide) (seed (h := 44) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 52) (w52 z).2.2 lo hi (by decide)

theorem w54 (z : Premises) : Frame 54 32 19 15 := by
  have lo : Wall 54 32 19 := advance (b := 53) (by decide) (by decide) (w53 z).1 (by decide) (seed (h := 58) (Compact.p3673) (by decide))
  have hi : Wall 54 33 15 := advance (b := 53) (by decide) (by decide) (w53 z).2.1 (by decide) (seed (h := 49) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 53) (w53 z).2.2 lo hi (by decide)

theorem w55 (z : Premises) : Frame 55 33 18 14 := by
  have lo : Wall 55 33 18 := advance (b := 54) (by decide) (by decide) (w54 z).2.1 (by decide) (seed (h := 56) (Small.p437) (by decide))
  have hi : Wall 55 34 14 := advance (b := 54) (by decide) (by decide) (weaken (E := 34) (w54 z).2.1 (by decide)) (by decide) (seed (h := 47) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 54) (w54 z).2.2 lo hi (by decide)

theorem w56 (z : Premises) : Frame 56 33 21 17 := by
  have lo : Wall 56 33 21 := advance (b := 55) (by decide) (by decide) (w55 z).1 (by decide) (seed (h := 63) (More.z1779) (by decide))
  have hi : Wall 56 34 17 := advance (b := 55) (by decide) (by decide) (w55 z).2.1 (by decide) (seed (h := 54) (Profile.pathBad 0 [71] (by decide +kernel)) (by decide))
  exact extend (b := 55) (w55 z).2.2 lo hi (by decide)

theorem w57 (z : Premises) : Frame 57 34 19 16 := by
  have lo : Wall 57 34 19 := advance (b := 56) (by decide) (by decide) (w56 z).2.1 (by decide) (seed (h := 59) (Small.p477) (by decide))
  have hi : Wall 57 35 16 := advance (b := 56) (by decide) (by decide) (weaken (E := 35) (w56 z).2.1 (by decide)) (by decide) (seed (h := 52) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 56) (w56 z).2.2 lo hi (by decide)

theorem w58 (z : Premises) : Frame 58 35 19 15 := by
  have lo : Wall 58 35 19 := advance (b := 57) (by decide) (by decide) (w57 z).2.1 (by decide) (seed (h := 59) (Small.p511) (by decide))
  have hi : Wall 58 36 15 := advance (b := 57) (by decide) (by decide) (weaken (E := 36) (w57 z).2.1 (by decide)) (by decide) (seed (h := 50) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 57) (w57 z).2.2 lo hi (by decide)

theorem w59 (z : Premises) : Frame 59 35 20 17 := by
  have lo : Wall 59 35 20 := advance (b := 58) (by decide) (by decide) (w58 z).1 (by decide) (seed (h := 62) (Compact.p4647) (by decide))
  have hi : Wall 59 36 17 := advance (b := 58) (by decide) (by decide) (w58 z).2.1 (by decide) (seed (h := 55) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 58) (w58 z).2.2 lo hi (by decide)

theorem w60 (z : Premises) : Frame 60 36 19 16 := by
  have lo : Wall 60 36 19 := advance (b := 59) (by decide) (by decide) (w59 z).2.1 (by decide) (seed (h := 60) (More.z2024) (by decide))
  have hi : Wall 60 37 16 := advance (b := 59) (by decide) (by decide) (weaken (E := 37) (w59 z).2.1 (by decide)) (by decide) (seed (h := 53) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 59) (w59 z).2.2 lo hi (by decide)

theorem w61 (z : Premises) : Frame 61 36 22 18 := by
  have lo : Wall 61 36 22 := advance (b := 60) (by decide) (by decide) (w60 z).1 (by decide) (seed (h := 67) (More.z1985) (by decide))
  have hi : Wall 61 37 18 := advance (b := 60) (by decide) (by decide) (w60 z).2.1 (by decide) (seed (h := 58) (Profile.pathBad 0 [77] (by decide +kernel)) (by decide))
  exact extend (b := 60) (w60 z).2.2 lo hi (by decide)

theorem w62 (z : Premises) : Frame 62 37 20 17 := by
  have lo : Wall 62 37 20 := advance (b := 61) (by decide) (by decide) (w61 z).2.1 (by decide) (seed (h := 63) (More.z2029) (by decide))
  have hi : Wall 62 38 17 := advance (b := 61) (by decide) (by decide) (weaken (E := 38) (w61 z).2.1 (by decide)) (by decide) (seed (h := 56) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 61) (w61 z).2.2 lo hi (by decide)

theorem w63 (z : Premises) : Frame 63 38 20 16 := by
  have lo : Wall 63 38 20 := advance (b := 62) (by decide) (by decide) (w62 z).2.1 (by decide) (seed (h := 63) (Profile.pathBad 0 [81] (by decide +kernel)) (by decide))
  have hi : Wall 63 39 16 := advance (b := 62) (by decide) (by decide) (weaken (E := 39) (w62 z).2.1 (by decide)) (by decide) (seed (h := 54) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 62) (w62 z).2.2 lo hi (by decide)

theorem w64 (z : Premises) : Frame 64 38 22 18 := by
  have lo : Wall 64 38 22 := advance (b := 63) (by decide) (by decide) (w63 z).1 (by decide) (seed (h := 68) (Compact.p5861) (by decide))
  have hi : Wall 64 39 18 := advance (b := 63) (by decide) (by decide) (w63 z).2.1 (by decide) (seed (h := 59) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 63) (w63 z).2.2 lo hi (by decide)

theorem w65 (z : Premises) : Frame 65 39 22 17 := by
  have lo : Wall 65 39 22 := advance (b := 64) (by decide) (by decide) (w64 z).2.1 (by decide) (seed (h := 68) (Small.p650) (by decide))
  have hi : Wall 65 40 17 := advance (b := 64) (by decide) (by decide) (weaken (E := 40) (w64 z).2.1 (by decide)) (by decide) (seed (h := 57) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 64) (w64 z).2.2 lo hi (by decide)

theorem w66 (z : Premises) : Frame 66 39 23 20 := by
  have lo : Wall 66 39 23 := advance (b := 65) (by decide) (by decide) (w65 z).1 (by decide) (seed (h := 71) (More.z2952) (by decide))
  have hi : Wall 66 40 20 := advance (b := 65) (by decide) (by decide) (w65 z).2.1 (by decide) (seed (h := 64) (Profile.pathBad 0 [84] (by decide +kernel)) (by decide))
  exact extend (b := 65) (w65 z).2.2 lo hi (by decide)

theorem w67 (z : Premises) : Frame 67 40 22 19 := by
  have lo : Wall 67 40 22 := advance (b := 66) (by decide) (by decide) (w66 z).2.1 (by decide) (seed (h := 69) (Small.p687) (by decide))
  have hi : Wall 67 41 19 := advance (b := 66) (by decide) (by decide) (weaken (E := 41) (w66 z).2.1 (by decide)) (by decide) (seed (h := 62) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 66) (w66 z).2.2 lo hi (by decide)

theorem w68 (z : Premises) : Frame 68 40 27 22 := by
  have lo : Wall 68 40 27 := advance (b := 67) (by decide) (by decide) (w67 z).1 (by decide) (seed (h := 80) (More.z3423) (by decide))
  have hi : Wall 68 41 22 := advance (b := 67) (by decide) (by decide) (w67 z).2.1 (by decide) (seed (h := 69) (Profile.pathBad 0 [88] (by decide +kernel)) (by decide))
  exact extend (b := 67) (w67 z).2.2 lo hi (by decide)

theorem w69 (z : Premises) : Frame 69 41 23 21 := by
  have lo : Wall 69 41 23 := advance (b := 68) (by decide) (by decide) (w68 z).2.1 (by decide) (seed (h := 72) (More.z3522) (by decide))
  have hi : Wall 69 42 21 := advance (b := 68) (by decide) (by decide) (weaken (E := 42) (w68 z).2.1 (by decide)) (by decide) (seed (h := 67) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 68) (w68 z).2.2 lo hi (by decide)

theorem w70 (z : Premises) : Frame 70 42 22 20 := by
  have lo : Wall 70 42 22 := advance (b := 69) (by decide) (by decide) (w69 z).2.1 (by decide) (seed (h := 70) (More.z4630) (by decide))
  have hi : Wall 70 43 20 := advance (b := 69) (by decide) (by decide) (weaken (E := 43) (w69 z).2.1 (by decide)) (by decide) (seed (h := 65) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 69) (w69 z).2.2 lo hi (by decide)

theorem w71 (z : Premises) : Frame 71 42 25 21 := by
  have lo : Wall 71 42 25 := advance (b := 70) (by decide) (by decide) (w70 z).1 (by decide) (seed (h := 77) (More.z3694) (by decide))
  have hi : Wall 71 43 21 := advance (b := 70) (by decide) (by decide) (w70 z).2.1 (by decide) (seed (h := 68) (Profile.pathBad 0 [90] (by decide +kernel)) (by decide))
  exact extend (b := 70) (w70 z).2.2 lo hi (by decide)

theorem w72 (z : Premises) : Frame 72 43 23 20 := by
  have lo : Wall 72 43 23 := advance (b := 71) (by decide) (by decide) (w71 z).2.1 (by decide) (seed (h := 73) (More.z4635) (by decide))
  have hi : Wall 72 44 20 := advance (b := 71) (by decide) (by decide) (weaken (E := 44) (w71 z).2.1 (by decide)) (by decide) (seed (h := 66) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 71) (w71 z).2.2 lo hi (by decide)

theorem w73 (z : Premises) : Frame 73 43 29 22 := by
  have lo : Wall 73 43 29 := advance (b := 72) (by decide) (by decide) (w72 z).1 (by decide) (seed (h := 86) (More.z4180) (by decide))
  have hi : Wall 73 44 22 := advance (b := 72) (by decide) (by decide) (w72 z).2.1 (by decide) (seed (h := 71) (More.z4698) (by decide))
  exact extend (b := 72) (w72 z).2.2 lo hi (by decide)

theorem w74 (z : Premises) : Frame 74 44 25 21 := by
  have lo : Wall 74 44 25 := advance (b := 73) (by decide) (by decide) (w73 z).2.1 (by decide) (seed (h := 78) (Small.p1025) (by decide))
  have hi : Wall 74 45 21 := advance (b := 73) (by decide) (by decide) (weaken (E := 45) (w73 z).2.1 (by decide)) (by decide) (seed (h := 69) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 73) (w73 z).2.2 lo hi (by decide)

theorem w75 (z : Premises) : Frame 75 45 23 20 := by
  have lo : Wall 75 45 23 := advance (b := 74) (by decide) (by decide) (w74 z).2.1 (by decide) (seed (h := 74) (More.z4637) (by decide))
  have hi : Wall 75 46 20 := advance (b := 74) (by decide) (by decide) (weaken (E := 46) (w74 z).2.1 (by decide)) (by decide) (seed (h := 67) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 74) (w74 z).2.2 lo hi (by decide)

theorem w76 (z : Premises) : Frame 76 45 26 22 := by
  have lo : Wall 76 45 26 := advance (b := 75) (by decide) (by decide) (w75 z).1 (by decide) (seed (h := 81) (Compact.p7908) (by decide))
  have hi : Wall 76 46 22 := advance (b := 75) (by decide) (by decide) (w75 z).2.1 (by decide) (seed (h := 72) (Profile.pathBad 0 [96] (by decide +kernel)) (by decide))
  exact extend (b := 75) (w75 z).2.2 lo hi (by decide)

theorem w77 (z : Premises) : Frame 77 46 24 21 := by
  have lo : Wall 77 46 24 := advance (b := 76) (by decide) (by decide) (w76 z).2.1 (by decide) (seed (h := 77) (More.z4716) (by decide))
  have hi : Wall 77 47 21 := advance (b := 76) (by decide) (by decide) (weaken (E := 47) (w76 z).2.1 (by decide)) (by decide) (seed (h := 70) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 76) (w76 z).2.2 lo hi (by decide)

theorem w78 (z : Premises) : Frame 78 46 30 24 := by
  have lo : Wall 78 46 30 := advance (b := 77) (by decide) (by decide) (w77 z).1 (by decide) (seed (h := 90) (More.z4605) (by decide))
  have hi : Wall 78 47 24 := advance (b := 77) (by decide) (by decide) (w77 z).2.1 (by decide) (seed (h := 77) (Profile.pathBad 0 [100] (by decide +kernel)) (by decide))
  exact extend (b := 77) (w77 z).2.2 lo hi (by decide)

theorem w79 (z : Premises) : Frame 79 47 26 23 := by
  have lo : Wall 79 47 26 := advance (b := 78) (by decide) (by decide) (w78 z).2.1 (by decide) (seed (h := 82) (More.z4750) (by decide))
  have hi : Wall 79 48 23 := advance (b := 78) (by decide) (by decide) (weaken (E := 48) (w78 z).2.1 (by decide)) (by decide) (seed (h := 75) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 78) (w78 z).2.2 lo hi (by decide)

theorem w80 (z : Premises) : Frame 80 48 24 22 := by
  have lo : Wall 80 48 24 := advance (b := 79) (by decide) (by decide) (w79 z).2.1 (by decide) (seed (h := 78) (Compact.p8288) (by decide))
  have hi : Wall 80 49 22 := advance (b := 79) (by decide) (by decide) (weaken (E := 49) (w79 z).2.1 (by decide)) (by decide) (seed (h := 73) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 79) (w79 z).2.2 lo hi (by decide)

theorem w81 (z : Premises) : Frame 81 48 27 24 := by
  have lo : Wall 81 48 27 := advance (b := 80) (by decide) (by decide) (w80 z).1 (by decide) (seed (h := 85) (Compact.p8977) (by decide))
  have hi : Wall 81 49 24 := advance (b := 80) (by decide) (by decide) (w80 z).2.1 (by decide) (seed (h := 78) (Profile.pathBad 0 [103] (by decide +kernel)) (by decide))
  exact extend (b := 80) (w80 z).2.2 lo hi (by decide)

theorem w82 (z : Premises) : Frame 82 49 26 23 := by
  have lo : Wall 82 49 26 := advance (b := 81) (by decide) (by decide) (w81 z).2.1 (by decide) (seed (h := 83) (More.z5117) (by decide))
  have hi : Wall 82 50 23 := advance (b := 81) (by decide) (by decide) (weaken (E := 50) (w81 z).2.1 (by decide)) (by decide) (seed (h := 76) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 81) (w81 z).2.2 lo hi (by decide)

theorem w83 (z : Premises) : Frame 83 49 29 24 := by
  have lo : Wall 83 49 29 := advance (b := 82) (by decide) (by decide) (w82 z).1 (by decide) (seed (h := 90) (More.z6402) (by decide))
  have hi : Wall 83 50 24 := advance (b := 82) (by decide) (by decide) (w82 z).2.1 (by decide) (seed (h := 79) (More.z5712) (by decide))
  exact extend (b := 82) (w82 z).2.2 lo hi (by decide)

theorem w84 (z : Premises) : Frame 84 50 28 24 := by
  have lo : Wall 84 50 28 := advance (b := 83) (by decide) (by decide) (w83 z).2.1 (by decide) (seed (h := 88) (Small.p1327) (by decide))
  have hi : Wall 84 51 24 := advance (b := 83) (by decide) (by decide) (weaken (E := 51) (w83 z).2.1 (by decide)) (by decide) (seed (h := 79) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 83) (w83 z).2.2 lo hi (by decide)

theorem w85 (z : Premises) : Frame 85 50 33 26 := by
  have lo : Wall 85 50 33 := advance (b := 84) (by decide) (by decide) (w84 z).1 (by decide) (seed (h := 99) (z.1.1.1.1.1.1.2.1) (by decide))
  have hi : Wall 85 51 26 := advance (b := 84) (by decide) (by decide) (w84 z).2.1 (by decide) (seed (h := 84) (Small.p1410) (by decide))
  exact extend (b := 84) (w84 z).2.2 lo hi (by decide)

theorem w86 (z : Premises) : Frame 86 51 29 25 := by
  have lo : Wall 86 51 29 := advance (b := 85) (by decide) (by decide) (w85 z).2.1 (by decide) (seed (h := 91) (Compact.p10105) (by decide))
  have hi : Wall 86 52 25 := advance (b := 85) (by decide) (by decide) (weaken (E := 52) (w85 z).2.1 (by decide)) (by decide) (seed (h := 82) (Profile.pathBad 0 [109] (by decide +kernel)) (by decide))
  exact extend (b := 85) (w85 z).2.2 lo hi (by decide)

theorem w87 (z : Premises) : Frame 87 52 29 24 := by
  have lo : Wall 87 52 29 := advance (b := 86) (by decide) (by decide) (w86 z).2.1 (by decide) (seed (h := 91) (Small.p1472) (by decide))
  have hi : Wall 87 53 24 := advance (b := 86) (by decide) (by decide) (weaken (E := 53) (w86 z).2.1 (by decide)) (by decide) (seed (h := 80) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 86) (w86 z).2.2 lo hi (by decide)

theorem w88 (z : Premises) : Frame 88 52 31 27 := by
  have lo : Wall 88 52 31 := advance (b := 87) (by decide) (by decide) (w87 z).1 (by decide) (seed (h := 96) (z.1.1.1.1.1.1.2.2.1) (by decide))
  have hi : Wall 88 53 27 := advance (b := 87) (by decide) (by decide) (w87 z).2.1 (by decide) (seed (h := 87) (Profile.pathBad 0 [113] (by decide +kernel)) (by decide))
  exact extend (b := 87) (w87 z).2.2 lo hi (by decide)

theorem w89 (z : Premises) : Frame 89 53 30 26 := by
  have lo : Wall 89 53 30 := advance (b := 88) (by decide) (by decide) (w88 z).2.1 (by decide) (seed (h := 94) (Small.p1576) (by decide))
  have hi : Wall 89 54 26 := advance (b := 88) (by decide) (by decide) (weaken (E := 54) (w88 z).2.1 (by decide)) (by decide) (seed (h := 85) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 88) (w88 z).2.2 lo hi (by decide)

theorem w90 (z : Premises) : Frame 90 53 33 30 := by
  have lo : Wall 90 53 33 := advance (b := 89) (by decide) (by decide) (w89 z).1 (by decide) (seed (h := 101) (z.1.1.1.1.1.1.2.2.2) (by decide))
  have hi : Wall 90 54 30 := advance (b := 89) (by decide) (by decide) (w89 z).2.1 (by decide) (seed (h := 94) (Compact.p10370) (by decide))
  exact extend (b := 89) (w89 z).2.2 lo hi (by decide)

theorem w91 (z : Premises) : Frame 91 54 31 29 := by
  have lo : Wall 91 54 31 := advance (b := 90) (by decide) (by decide) (w90 z).2.1 (by decide) (seed (h := 97) (Compact.p11376) (by decide))
  have hi : Wall 91 55 29 := advance (b := 90) (by decide) (by decide) (weaken (E := 55) (w90 z).2.1 (by decide)) (by decide) (seed (h := 92) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 90) (w90 z).2.2 lo hi (by decide)

theorem w92 (z : Premises) : Frame 92 55 31 28 := by
  have lo : Wall 92 55 31 := advance (b := 91) (by decide) (by decide) (w91 z).2.1 (by decide) (seed (h := 97) (Compact.p11473) (by decide))
  have hi : Wall 92 56 28 := advance (b := 91) (by decide) (by decide) (weaken (E := 56) (w91 z).2.1 (by decide)) (by decide) (seed (h := 90) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 91) (w91 z).2.2 lo hi (by decide)

theorem w93 (z : Premises) : Frame 93 55 32 28 := by
  have lo : Wall 93 55 32 := advance (b := 92) (by decide) (by decide) (w92 z).1 (by decide) (seed (h := 100) (z.1.1.1.1.1.2.1.1) (by decide))
  have hi : Wall 93 56 28 := advance (b := 92) (by decide) (by decide) (w92 z).2.1 (by decide) (seed (h := 91) (Profile.pathBad 0 [119] (by decide +kernel)) (by decide))
  exact extend (b := 92) (w92 z).2.2 lo hi (by decide)

theorem w94 (z : Premises) : Frame 94 56 31 27 := by
  have lo : Wall 94 56 31 := advance (b := 93) (by decide) (by decide) (w93 z).2.1 (by decide) (seed (h := 98) (Small.p1748) (by decide))
  have hi : Wall 94 57 27 := advance (b := 93) (by decide) (by decide) (weaken (E := 57) (w93 z).2.1 (by decide)) (by decide) (seed (h := 89) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 93) (w93 z).2.2 lo hi (by decide)

theorem w95 (z : Premises) : Frame 95 56 36 31 := by
  have lo : Wall 95 56 36 := advance (b := 94) (by decide) (by decide) (w94 z).1 (by decide) (seed (h := 109) (z.1.1.1.1.1.2.1.2) (by decide))
  have hi : Wall 95 57 31 := advance (b := 94) (by decide) (by decide) (w94 z).2.1 (by decide) (seed (h := 98) (Profile.pathBad 0 [124, 122] (by decide +kernel)) (by decide))
  exact extend (b := 94) (w94 z).2.2 lo hi (by decide)

theorem w96 (z : Premises) : Frame 96 57 33 30 := by
  have lo : Wall 96 57 33 := advance (b := 95) (by decide) (by decide) (w95 z).2.1 (by decide) (seed (h := 103) (Compact.p12429) (by decide))
  have hi : Wall 96 58 30 := advance (b := 95) (by decide) (by decide) (weaken (E := 58) (w95 z).2.1 (by decide)) (by decide) (seed (h := 96) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 95) (w95 z).2.2 lo hi (by decide)

theorem w97 (z : Premises) : Frame 97 58 32 29 := by
  have lo : Wall 97 58 32 := advance (b := 96) (by decide) (by decide) (w96 z).2.1 (by decide) (seed (h := 101) (Small.p1891) (by decide))
  have hi : Wall 97 59 29 := advance (b := 96) (by decide) (by decide) (weaken (E := 59) (w96 z).2.1 (by decide)) (by decide) (seed (h := 94) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 96) (w96 z).2.2 lo hi (by decide)

theorem w98 (z : Premises) : Frame 98 58 33 30 := by
  have lo : Wall 98 58 33 := advance (b := 97) (by decide) (by decide) (w97 z).1 (by decide) (seed (h := 104) (Compact.p13005) (by decide))
  have hi : Wall 98 59 30 := advance (b := 97) (by decide) (by decide) (w97 z).2.1 (by decide) (seed (h := 97) (Profile.pathBad 0 [126] (by decide +kernel)) (by decide))
  exact extend (b := 97) (w97 z).2.2 lo hi (by decide)

theorem w99 (z : Premises) : Frame 99 59 33 29 := by
  have lo : Wall 99 59 33 := advance (b := 98) (by decide) (by decide) (w98 z).2.1 (by decide) (seed (h := 104) (Small.p1939) (by decide))
  have hi : Wall 99 60 29 := advance (b := 98) (by decide) (by decide) (weaken (E := 60) (w98 z).2.1 (by decide)) (by decide) (seed (h := 95) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 98) (w98 z).2.2 lo hi (by decide)

theorem w100 (z : Premises) : Frame 100 59 36 32 := by
  have lo : Wall 100 59 36 := advance (b := 99) (by decide) (by decide) (w99 z).1 (by decide) (seed (h := 111) (z.1.1.1.1.1.2.2.1) (by decide))
  have hi : Wall 100 60 32 := advance (b := 99) (by decide) (by decide) (w99 z).2.1 (by decide) (seed (h := 102) (Profile.pathBad 0 [130] (by decide +kernel)) (by decide))
  exact extend (b := 99) (w99 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
