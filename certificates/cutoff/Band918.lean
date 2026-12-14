import Band900
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w901 (z : Premises) : Frame 901 530 295 279 := by
  have lo : Wall 901 530 295 := advance (b := 900) (by decide) (by decide) (w900 z).1 (by decide) (seed (h := 959) (z.2.2.2.2.2.2.2.1) (by decide))
  have hi : Wall 901 531 279 := advance (b := 900) (by decide) (by decide) (w900 z).2.1 (by decide) (seed (h := 926) (Profile.pathBad 0 [1178] (by decide +kernel)) (by decide))
  exact extend (b := 900) (w900 z).2.2 lo hi (by decide)

theorem w902 (z : Premises) : Frame 902 531 288 278 := by
  have lo : Wall 902 531 288 := advance (b := 901) (by decide) (by decide) (w901 z).2.1 (by decide) (seed (h := 945) (Profile.pathBad 0 [1188] (by decide +kernel)) (by decide))
  have hi : Wall 902 532 278 := advance (b := 901) (by decide) (by decide) (weaken (E := 532) (w901 z).2.1 (by decide)) (by decide) (seed (h := 924) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 901) (w901 z).2.2 lo hi (by decide)

theorem w903 (z : Premises) : Frame 903 532 282 277 := by
  have lo : Wall 903 532 282 := advance (b := 902) (by decide) (by decide) (w902 z).2.1 (by decide) (seed (h := 933) (Profile.pathBad 0 [1183] (by decide +kernel)) (by decide))
  have hi : Wall 903 533 277 := advance (b := 902) (by decide) (by decide) (weaken (E := 533) (w902 z).2.1 (by decide)) (by decide) (seed (h := 922) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 902) (w902 z).2.2 lo hi (by decide)

theorem w904 (z : Premises) : Frame 904 532 292 277 := by
  have lo : Wall 904 532 292 := advance (b := 903) (by decide) (by decide) (w903 z).1 (by decide) (seed (h := 954) (Profile.pathBad 0 [1194] (by decide +kernel)) (by decide))
  have hi : Wall 904 533 277 := advance (b := 903) (by decide) (by decide) (w903 z).2.1 (by decide) (seed (h := 923) (Profile.pathBad 0 [1179] (by decide +kernel)) (by decide))
  exact extend (b := 903) (w903 z).2.2 lo hi (by decide)

theorem w905 (z : Premises) : Frame 905 533 285 276 := by
  have lo : Wall 905 533 285 := advance (b := 904) (by decide) (by decide) (w904 z).2.1 (by decide) (seed (h := 940) (Profile.pathBad 0 [1188] (by decide +kernel)) (by decide))
  have hi : Wall 905 534 276 := advance (b := 904) (by decide) (by decide) (weaken (E := 534) (w904 z).2.1 (by decide)) (by decide) (seed (h := 921) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 904) (w904 z).2.2 lo hi (by decide)

theorem w906 (z : Premises) : Frame 906 533 297 280 := by
  have lo : Wall 906 533 297 := advance (b := 905) (by decide) (by decide) (w905 z).1 (by decide) (seed (h := 965) (z.2.2.2.2.2.2.2.2.1) (by decide))
  have hi : Wall 906 534 280 := advance (b := 905) (by decide) (by decide) (w905 z).2.1 (by decide) (seed (h := 930) (Profile.pathBad 0 [1184] (by decide +kernel)) (by decide))
  exact extend (b := 905) (w905 z).2.2 lo hi (by decide)

theorem w907 (z : Premises) : Frame 907 534 288 279 := by
  have lo : Wall 907 534 288 := advance (b := 906) (by decide) (by decide) (w906 z).2.1 (by decide) (seed (h := 947) (Profile.pathBad 0 [1193] (by decide +kernel)) (by decide))
  have hi : Wall 907 535 279 := advance (b := 906) (by decide) (by decide) (weaken (E := 535) (w906 z).2.1 (by decide)) (by decide) (seed (h := 928) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 906) (w906 z).2.2 lo hi (by decide)

theorem w908 (z : Premises) : Frame 908 535 282 278 := by
  have lo : Wall 908 535 282 := advance (b := 907) (by decide) (by decide) (w907 z).2.1 (by decide) (seed (h := 935) (Profile.pathBad 0 [1188] (by decide +kernel)) (by decide))
  have hi : Wall 908 536 278 := advance (b := 907) (by decide) (by decide) (weaken (E := 536) (w907 z).2.1 (by decide)) (by decide) (seed (h := 926) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 907) (w907 z).2.2 lo hi (by decide)

theorem w909 (z : Premises) : Frame 909 535 292 278 := by
  have lo : Wall 909 535 292 := advance (b := 908) (by decide) (by decide) (w908 z).1 (by decide) (seed (h := 956) (Profile.pathBad 0 [1199] (by decide +kernel)) (by decide))
  have hi : Wall 909 536 278 := advance (b := 908) (by decide) (by decide) (w908 z).2.1 (by decide) (seed (h := 927) (Profile.pathBad 0 [1185] (by decide +kernel)) (by decide))
  exact extend (b := 908) (w908 z).2.2 lo hi (by decide)

theorem w910 (z : Premises) : Frame 910 536 285 277 := by
  have lo : Wall 910 536 285 := advance (b := 909) (by decide) (by decide) (w909 z).2.1 (by decide) (seed (h := 942) (Profile.pathBad 0 [1193] (by decide +kernel)) (by decide))
  have hi : Wall 910 537 277 := advance (b := 909) (by decide) (by decide) (weaken (E := 537) (w909 z).2.1 (by decide)) (by decide) (seed (h := 925) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 909) (w909 z).2.2 lo hi (by decide)

theorem w911 (z : Premises) : Frame 911 536 298 280 := by
  have lo : Wall 911 536 298 := advance (b := 910) (by decide) (by decide) (w910 z).1 (by decide) (seed (h := 969) (Profile.pathBad 0 [1207, 1205] (by decide +kernel)) (by decide))
  have hi : Wall 911 537 280 := advance (b := 910) (by decide) (by decide) (w910 z).2.1 (by decide) (seed (h := 932) (Profile.pathBad 0 [1189] (by decide +kernel)) (by decide))
  exact extend (b := 910) (w910 z).2.2 lo hi (by decide)

theorem w912 (z : Premises) : Frame 912 537 288 279 := by
  have lo : Wall 912 537 288 := advance (b := 911) (by decide) (by decide) (w911 z).2.1 (by decide) (seed (h := 949) (Profile.pathBad 0 [1198] (by decide +kernel)) (by decide))
  have hi : Wall 912 538 279 := advance (b := 911) (by decide) (by decide) (weaken (E := 538) (w911 z).2.1 (by decide)) (by decide) (seed (h := 930) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 911) (w911 z).2.2 lo hi (by decide)

theorem w913 (z : Premises) : Frame 913 538 283 278 := by
  have lo : Wall 913 538 283 := advance (b := 912) (by decide) (by decide) (w912 z).2.1 (by decide) (seed (h := 939) (Profile.pathBad 0 [1194] (by decide +kernel)) (by decide))
  have hi : Wall 913 539 278 := advance (b := 912) (by decide) (by decide) (weaken (E := 539) (w912 z).2.1 (by decide)) (by decide) (seed (h := 928) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 912) (w912 z).2.2 lo hi (by decide)

theorem w914 (z : Premises) : Frame 914 538 292 279 := by
  have lo : Wall 914 538 292 := advance (b := 913) (by decide) (by decide) (w913 z).1 (by decide) (seed (h := 958) (Profile.pathBad 0 [1204] (by decide +kernel)) (by decide))
  have hi : Wall 914 539 279 := advance (b := 913) (by decide) (by decide) (w913 z).2.1 (by decide) (seed (h := 931) (Profile.pathBad 0 [1191] (by decide +kernel)) (by decide))
  exact extend (b := 913) (w913 z).2.2 lo hi (by decide)

theorem w915 (z : Premises) : Frame 915 539 286 278 := by
  have lo : Wall 915 539 286 := advance (b := 914) (by decide) (by decide) (w914 z).2.1 (by decide) (seed (h := 946) (Profile.pathBad 0 [1199] (by decide +kernel)) (by decide))
  have hi : Wall 915 540 278 := advance (b := 914) (by decide) (by decide) (weaken (E := 540) (w914 z).2.1 (by decide)) (by decide) (seed (h := 929) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 914) (w914 z).2.2 lo hi (by decide)

theorem w916 (z : Premises) : Frame 916 539 297 281 := by
  have lo : Wall 916 539 297 := advance (b := 915) (by decide) (by decide) (w915 z).1 (by decide) (seed (h := 969) (Profile.pathBad 0 [1211] (by decide +kernel)) (by decide))
  have hi : Wall 916 540 281 := advance (b := 915) (by decide) (by decide) (w915 z).2.1 (by decide) (seed (h := 936) (Profile.pathBad 0 [1195] (by decide +kernel)) (by decide))
  exact extend (b := 915) (w915 z).2.2 lo hi (by decide)

theorem w917 (z : Premises) : Frame 917 540 289 280 := by
  have lo : Wall 917 540 289 := advance (b := 916) (by decide) (by decide) (w916 z).2.1 (by decide) (seed (h := 953) (Profile.pathBad 0 [1204] (by decide +kernel)) (by decide))
  have hi : Wall 917 541 280 := advance (b := 916) (by decide) (by decide) (weaken (E := 541) (w916 z).2.1 (by decide)) (by decide) (seed (h := 934) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 916) (w916 z).2.2 lo hi (by decide)

theorem w918 (z : Premises) : Frame 918 540 301 284 := by
  have lo : Wall 918 540 301 := advance (b := 917) (by decide) (by decide) (w917 z).1 (by decide) (seed (h := 978) (z.2.2.2.2.2.2.2.2.2) (by decide))
  have hi : Wall 918 541 284 := advance (b := 917) (by decide) (by decide) (w917 z).2.1 (by decide) (seed (h := 943) (Profile.pathBad 0 [1200] (by decide +kernel)) (by decide))
  exact extend (b := 917) (w917 z).2.2 lo hi (by decide)

/-- This is a conditional reduction. The local premises are explicit in Needed.lean. -/
theorem conditional270 (z : Premises) (d n : ℕ) (hn : d < n) (ratio : 10*n ≤ 27*d) : Exact d n := by
  by_cases big : 541 ≤ d
  · exact improved_large d n big hn ratio
  have result := (w918 z).2.2 (n-d) (by omega) (by omega) d (by omega)
  rwa [Nat.add_sub_of_le hn.le] at result
end GroupCutoff.Strategy.Sweep
