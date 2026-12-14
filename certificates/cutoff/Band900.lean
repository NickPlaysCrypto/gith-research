import Band800
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w801 (z : Premises) : Frame 801 472 252 247 := by
  have lo : Wall 801 472 252 := advance (b := 800) (by decide) (by decide) (w800 z).2.1 (by decide) (seed (h := 831) (Profile.pathBad 0 [1051] (by decide +kernel)) (by decide))
  have hi : Wall 801 473 247 := advance (b := 800) (by decide) (by decide) (weaken (E := 473) (w800 z).2.1 (by decide)) (by decide) (seed (h := 820) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 800) (w800 z).2.2 lo hi (by decide)

theorem w802 (z : Premises) : Frame 802 472 262 247 := by
  have lo : Wall 802 472 262 := advance (b := 801) (by decide) (by decide) (w801 z).1 (by decide) (seed (h := 852) (z.2.2.2.1.2.2.2.1) (by decide))
  have hi : Wall 802 473 247 := advance (b := 801) (by decide) (by decide) (w801 z).2.1 (by decide) (seed (h := 821) (Profile.pathBad 0 [1047] (by decide +kernel)) (by decide))
  exact extend (b := 801) (w801 z).2.2 lo hi (by decide)

theorem w803 (z : Premises) : Frame 803 473 256 246 := by
  have lo : Wall 803 473 256 := advance (b := 802) (by decide) (by decide) (w802 z).2.1 (by decide) (seed (h := 840) (Profile.pathBad 0 [1057] (by decide +kernel)) (by decide))
  have hi : Wall 803 474 246 := advance (b := 802) (by decide) (by decide) (weaken (E := 474) (w802 z).2.1 (by decide)) (by decide) (seed (h := 819) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 802) (w802 z).2.2 lo hi (by decide)

theorem w804 (z : Premises) : Frame 804 473 268 250 := by
  have lo : Wall 804 473 268 := advance (b := 803) (by decide) (by decide) (w803 z).1 (by decide) (seed (h := 865) (z.2.2.2.1.2.2.2.2.1) (by decide))
  have hi : Wall 804 474 250 := advance (b := 803) (by decide) (by decide) (w803 z).2.1 (by decide) (seed (h := 828) (Profile.pathBad 0 [1052] (by decide +kernel)) (by decide))
  exact extend (b := 803) (w803 z).2.2 lo hi (by decide)

theorem w805 (z : Premises) : Frame 805 474 260 249 := by
  have lo : Wall 805 474 260 := advance (b := 804) (by decide) (by decide) (w804 z).2.1 (by decide) (seed (h := 849) (Profile.pathBad 0 [1063] (by decide +kernel)) (by decide))
  have hi : Wall 805 475 249 := advance (b := 804) (by decide) (by decide) (weaken (E := 475) (w804 z).2.1 (by decide)) (by decide) (seed (h := 826) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 804) (w804 z).2.2 lo hi (by decide)

theorem w806 (z : Premises) : Frame 806 475 253 248 := by
  have lo : Wall 806 475 253 := advance (b := 805) (by decide) (by decide) (w805 z).2.1 (by decide) (seed (h := 835) (Profile.pathBad 0 [1057] (by decide +kernel)) (by decide))
  have hi : Wall 806 476 248 := advance (b := 805) (by decide) (by decide) (weaken (E := 476) (w805 z).2.1 (by decide)) (by decide) (seed (h := 824) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 805) (w805 z).2.2 lo hi (by decide)

theorem w807 (z : Premises) : Frame 807 475 264 248 := by
  have lo : Wall 807 475 264 := advance (b := 806) (by decide) (by decide) (w806 z).1 (by decide) (seed (h := 858) (z.2.2.2.1.2.2.2.2.2) (by decide))
  have hi : Wall 807 476 248 := advance (b := 806) (by decide) (by decide) (w806 z).2.1 (by decide) (seed (h := 825) (Profile.pathBad 0 [1053] (by decide +kernel)) (by decide))
  exact extend (b := 806) (w806 z).2.2 lo hi (by decide)

theorem w808 (z : Premises) : Frame 808 476 256 247 := by
  have lo : Wall 808 476 256 := advance (b := 807) (by decide) (by decide) (w807 z).2.1 (by decide) (seed (h := 842) (Profile.pathBad 0 [1062] (by decide +kernel)) (by decide))
  have hi : Wall 808 477 247 := advance (b := 807) (by decide) (by decide) (weaken (E := 477) (w807 z).2.1 (by decide)) (by decide) (seed (h := 823) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 807) (w807 z).2.2 lo hi (by decide)

theorem w809 (z : Premises) : Frame 809 476 267 251 := by
  have lo : Wall 809 476 267 := advance (b := 808) (by decide) (by decide) (w808 z).1 (by decide) (seed (h := 865) (z.2.2.2.2.1.1.1.1) (by decide))
  have hi : Wall 809 477 251 := advance (b := 808) (by decide) (by decide) (w808 z).2.1 (by decide) (seed (h := 832) (Profile.pathBad 0 [1058] (by decide +kernel)) (by decide))
  exact extend (b := 808) (w808 z).2.2 lo hi (by decide)

theorem w810 (z : Premises) : Frame 810 477 260 250 := by
  have lo : Wall 810 477 260 := advance (b := 809) (by decide) (by decide) (w809 z).2.1 (by decide) (seed (h := 851) (Profile.pathBad 0 [1068] (by decide +kernel)) (by decide))
  have hi : Wall 810 478 250 := advance (b := 809) (by decide) (by decide) (weaken (E := 478) (w809 z).2.1 (by decide)) (by decide) (seed (h := 830) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 809) (w809 z).2.2 lo hi (by decide)

theorem w811 (z : Premises) : Frame 811 478 253 249 := by
  have lo : Wall 811 478 253 := advance (b := 810) (by decide) (by decide) (w810 z).2.1 (by decide) (seed (h := 837) (Profile.pathBad 0 [1062] (by decide +kernel)) (by decide))
  have hi : Wall 811 479 249 := advance (b := 810) (by decide) (by decide) (weaken (E := 479) (w810 z).2.1 (by decide)) (by decide) (seed (h := 828) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 810) (w810 z).2.2 lo hi (by decide)

theorem w812 (z : Premises) : Frame 812 478 266 249 := by
  have lo : Wall 812 478 266 := advance (b := 811) (by decide) (by decide) (w811 z).1 (by decide) (seed (h := 864) (Profile.pathBad 0 [1076, 1074] (by decide +kernel)) (by decide))
  have hi : Wall 812 479 249 := advance (b := 811) (by decide) (by decide) (w811 z).2.1 (by decide) (seed (h := 829) (Profile.pathBad 0 [1059] (by decide +kernel)) (by decide))
  exact extend (b := 811) (w811 z).2.2 lo hi (by decide)

theorem w813 (z : Premises) : Frame 813 479 256 248 := by
  have lo : Wall 813 479 256 := advance (b := 812) (by decide) (by decide) (w812 z).2.1 (by decide) (seed (h := 844) (Profile.pathBad 0 [1067] (by decide +kernel)) (by decide))
  have hi : Wall 813 480 248 := advance (b := 812) (by decide) (by decide) (weaken (E := 480) (w812 z).2.1 (by decide)) (by decide) (seed (h := 827) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 812) (w812 z).2.2 lo hi (by decide)

theorem w814 (z : Premises) : Frame 814 479 266 251 := by
  have lo : Wall 814 479 266 := advance (b := 813) (by decide) (by decide) (w813 z).1 (by decide) (seed (h := 865) (z.2.2.2.2.1.1.1.2) (by decide))
  have hi : Wall 814 480 251 := advance (b := 813) (by decide) (by decide) (w813 z).2.1 (by decide) (seed (h := 834) (Profile.pathBad 0 [1063] (by decide +kernel)) (by decide))
  exact extend (b := 813) (w813 z).2.2 lo hi (by decide)

theorem w815 (z : Premises) : Frame 815 480 260 250 := by
  have lo : Wall 815 480 260 := advance (b := 814) (by decide) (by decide) (w814 z).2.1 (by decide) (seed (h := 853) (Profile.pathBad 0 [1073] (by decide +kernel)) (by decide))
  have hi : Wall 815 481 250 := advance (b := 814) (by decide) (by decide) (weaken (E := 481) (w814 z).2.1 (by decide)) (by decide) (seed (h := 832) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 814) (w814 z).2.2 lo hi (by decide)

theorem w816 (z : Premises) : Frame 816 480 272 254 := by
  have lo : Wall 816 480 272 := advance (b := 815) (by decide) (by decide) (w815 z).1 (by decide) (seed (h := 878) (z.2.2.2.2.1.1.2.1) (by decide))
  have hi : Wall 816 481 254 := advance (b := 815) (by decide) (by decide) (w815 z).2.1 (by decide) (seed (h := 841) (Profile.pathBad 0 [1068] (by decide +kernel)) (by decide))
  exact extend (b := 815) (w815 z).2.2 lo hi (by decide)

theorem w817 (z : Premises) : Frame 817 481 265 253 := by
  have lo : Wall 817 481 265 := advance (b := 816) (by decide) (by decide) (w816 z).2.1 (by decide) (seed (h := 864) (Profile.pathBad 0 [1080] (by decide +kernel)) (by decide))
  have hi : Wall 817 482 253 := advance (b := 816) (by decide) (by decide) (weaken (E := 482) (w816 z).2.1 (by decide)) (by decide) (seed (h := 839) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 816) (w816 z).2.2 lo hi (by decide)

theorem w818 (z : Premises) : Frame 818 482 257 252 := by
  have lo : Wall 818 482 257 := advance (b := 817) (by decide) (by decide) (w817 z).2.1 (by decide) (seed (h := 848) (Profile.pathBad 0 [1073] (by decide +kernel)) (by decide))
  have hi : Wall 818 483 252 := advance (b := 817) (by decide) (by decide) (weaken (E := 483) (w817 z).2.1 (by decide)) (by decide) (seed (h := 837) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 817) (w817 z).2.2 lo hi (by decide)

theorem w819 (z : Premises) : Frame 819 482 268 252 := by
  have lo : Wall 819 482 268 := advance (b := 818) (by decide) (by decide) (w818 z).1 (by decide) (seed (h := 871) (z.2.2.2.2.1.1.2.2.1) (by decide))
  have hi : Wall 819 483 252 := advance (b := 818) (by decide) (by decide) (w818 z).2.1 (by decide) (seed (h := 838) (Profile.pathBad 0 [1069] (by decide +kernel)) (by decide))
  exact extend (b := 818) (w818 z).2.2 lo hi (by decide)

theorem w820 (z : Premises) : Frame 820 483 260 251 := by
  have lo : Wall 820 483 260 := advance (b := 819) (by decide) (by decide) (w819 z).2.1 (by decide) (seed (h := 855) (Profile.pathBad 0 [1078] (by decide +kernel)) (by decide))
  have hi : Wall 820 484 251 := advance (b := 819) (by decide) (by decide) (weaken (E := 484) (w819 z).2.1 (by decide)) (by decide) (seed (h := 836) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 819) (w819 z).2.2 lo hi (by decide)

theorem w821 (z : Premises) : Frame 821 483 274 255 := by
  have lo : Wall 821 483 274 := advance (b := 820) (by decide) (by decide) (w820 z).1 (by decide) (seed (h := 884) (z.2.2.2.2.1.1.2.2.2) (by decide))
  have hi : Wall 821 484 255 := advance (b := 820) (by decide) (by decide) (w820 z).2.1 (by decide) (seed (h := 845) (Profile.pathBad 0 [1074] (by decide +kernel)) (by decide))
  exact extend (b := 820) (w820 z).2.2 lo hi (by decide)

theorem w822 (z : Premises) : Frame 822 484 265 254 := by
  have lo : Wall 822 484 265 := advance (b := 821) (by decide) (by decide) (w821 z).2.1 (by decide) (seed (h := 866) (Profile.pathBad 0 [1085] (by decide +kernel)) (by decide))
  have hi : Wall 822 485 254 := advance (b := 821) (by decide) (by decide) (weaken (E := 485) (w821 z).2.1 (by decide)) (by decide) (seed (h := 843) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 821) (w821 z).2.2 lo hi (by decide)

theorem w823 (z : Premises) : Frame 823 485 258 253 := by
  have lo : Wall 823 485 258 := advance (b := 822) (by decide) (by decide) (w822 z).2.1 (by decide) (seed (h := 852) (Profile.pathBad 0 [1079] (by decide +kernel)) (by decide))
  have hi : Wall 823 486 253 := advance (b := 822) (by decide) (by decide) (weaken (E := 486) (w822 z).2.1 (by decide)) (by decide) (seed (h := 841) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 822) (w822 z).2.2 lo hi (by decide)

theorem w824 (z : Premises) : Frame 824 485 271 253 := by
  have lo : Wall 824 485 271 := advance (b := 823) (by decide) (by decide) (w823 z).1 (by decide) (seed (h := 879) (Profile.pathBad 0 [1093, 1091] (by decide +kernel)) (by decide))
  have hi : Wall 824 486 253 := advance (b := 823) (by decide) (by decide) (w823 z).2.1 (by decide) (seed (h := 842) (Profile.pathBad 0 [1075] (by decide +kernel)) (by decide))
  exact extend (b := 823) (w823 z).2.2 lo hi (by decide)

theorem w825 (z : Premises) : Frame 825 486 261 252 := by
  have lo : Wall 825 486 261 := advance (b := 824) (by decide) (by decide) (w824 z).2.1 (by decide) (seed (h := 859) (Profile.pathBad 0 [1084] (by decide +kernel)) (by decide))
  have hi : Wall 825 487 252 := advance (b := 824) (by decide) (by decide) (weaken (E := 487) (w824 z).2.1 (by decide)) (by decide) (seed (h := 840) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 824) (w824 z).2.2 lo hi (by decide)

theorem w826 (z : Premises) : Frame 826 486 271 255 := by
  have lo : Wall 826 486 271 := advance (b := 825) (by decide) (by decide) (w825 z).1 (by decide) (seed (h := 880) (z.2.2.2.2.1.2.1.1) (by decide))
  have hi : Wall 826 487 255 := advance (b := 825) (by decide) (by decide) (w825 z).2.1 (by decide) (seed (h := 847) (Profile.pathBad 0 [1079] (by decide +kernel)) (by decide))
  exact extend (b := 825) (w825 z).2.2 lo hi (by decide)

theorem w827 (z : Premises) : Frame 827 487 265 254 := by
  have lo : Wall 827 487 265 := advance (b := 826) (by decide) (by decide) (w826 z).2.1 (by decide) (seed (h := 868) (Profile.pathBad 0 [1090] (by decide +kernel)) (by decide))
  have hi : Wall 827 488 254 := advance (b := 826) (by decide) (by decide) (weaken (E := 488) (w826 z).2.1 (by decide)) (by decide) (seed (h := 845) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 826) (w826 z).2.2 lo hi (by decide)

theorem w828 (z : Premises) : Frame 828 488 258 253 := by
  have lo : Wall 828 488 258 := advance (b := 827) (by decide) (by decide) (w827 z).2.1 (by decide) (seed (h := 854) (Profile.pathBad 0 [1084] (by decide +kernel)) (by decide))
  have hi : Wall 828 489 253 := advance (b := 827) (by decide) (by decide) (weaken (E := 489) (w827 z).2.1 (by decide)) (by decide) (seed (h := 843) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 827) (w827 z).2.2 lo hi (by decide)

theorem w829 (z : Premises) : Frame 829 488 270 254 := by
  have lo : Wall 829 488 270 := advance (b := 828) (by decide) (by decide) (w828 z).1 (by decide) (seed (h := 879) (Profile.pathBad 0 [1097] (by decide +kernel)) (by decide))
  have hi : Wall 829 489 254 := advance (b := 828) (by decide) (by decide) (w828 z).2.1 (by decide) (seed (h := 846) (Profile.pathBad 0 [1081] (by decide +kernel)) (by decide))
  exact extend (b := 828) (w828 z).2.2 lo hi (by decide)

theorem w830 (z : Premises) : Frame 830 489 261 253 := by
  have lo : Wall 830 489 261 := advance (b := 829) (by decide) (by decide) (w829 z).2.1 (by decide) (seed (h := 861) (Profile.pathBad 0 [1089] (by decide +kernel)) (by decide))
  have hi : Wall 830 490 253 := advance (b := 829) (by decide) (by decide) (weaken (E := 490) (w829 z).2.1 (by decide)) (by decide) (seed (h := 844) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 829) (w829 z).2.2 lo hi (by decide)

theorem w831 (z : Premises) : Frame 831 489 272 256 := by
  have lo : Wall 831 489 272 := advance (b := 830) (by decide) (by decide) (w830 z).1 (by decide) (seed (h := 884) (z.2.2.2.2.1.2.1.2.1) (by decide))
  have hi : Wall 831 490 256 := advance (b := 830) (by decide) (by decide) (w830 z).2.1 (by decide) (seed (h := 851) (Profile.pathBad 0 [1085] (by decide +kernel)) (by decide))
  exact extend (b := 830) (w830 z).2.2 lo hi (by decide)

theorem w832 (z : Premises) : Frame 832 490 265 255 := by
  have lo : Wall 832 490 265 := advance (b := 831) (by decide) (by decide) (w831 z).2.1 (by decide) (seed (h := 870) (Profile.pathBad 0 [1095] (by decide +kernel)) (by decide))
  have hi : Wall 832 491 255 := advance (b := 831) (by decide) (by decide) (weaken (E := 491) (w831 z).2.1 (by decide)) (by decide) (seed (h := 849) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 831) (w831 z).2.2 lo hi (by decide)

theorem w833 (z : Premises) : Frame 833 490 278 259 := by
  have lo : Wall 833 490 278 := advance (b := 832) (by decide) (by decide) (w832 z).1 (by decide) (seed (h := 897) (z.2.2.2.2.1.2.1.2.2) (by decide))
  have hi : Wall 833 491 259 := advance (b := 832) (by decide) (by decide) (w832 z).2.1 (by decide) (seed (h := 858) (Profile.pathBad 0 [1090] (by decide +kernel)) (by decide))
  exact extend (b := 832) (w832 z).2.2 lo hi (by decide)

theorem w834 (z : Premises) : Frame 834 491 269 258 := by
  have lo : Wall 834 491 269 := advance (b := 833) (by decide) (by decide) (w833 z).2.1 (by decide) (seed (h := 879) (Profile.pathBad 0 [1101] (by decide +kernel)) (by decide))
  have hi : Wall 834 492 258 := advance (b := 833) (by decide) (by decide) (weaken (E := 492) (w833 z).2.1 (by decide)) (by decide) (seed (h := 856) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 833) (w833 z).2.2 lo hi (by decide)

theorem w835 (z : Premises) : Frame 835 492 262 257 := by
  have lo : Wall 835 492 262 := advance (b := 834) (by decide) (by decide) (w834 z).2.1 (by decide) (seed (h := 865) (Profile.pathBad 0 [1095] (by decide +kernel)) (by decide))
  have hi : Wall 835 493 257 := advance (b := 834) (by decide) (by decide) (weaken (E := 493) (w834 z).2.1 (by decide)) (by decide) (seed (h := 854) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 834) (w834 z).2.2 lo hi (by decide)

theorem w836 (z : Premises) : Frame 836 492 278 257 := by
  have lo : Wall 836 492 278 := advance (b := 835) (by decide) (by decide) (w835 z).1 (by decide) (seed (h := 898) (Profile.pathBad 0 [1112, 1110] (by decide +kernel)) (by decide))
  have hi : Wall 836 493 257 := advance (b := 835) (by decide) (by decide) (w835 z).2.1 (by decide) (seed (h := 855) (Profile.pathBad 0 [1091] (by decide +kernel)) (by decide))
  exact extend (b := 835) (w835 z).2.2 lo hi (by decide)

theorem w837 (z : Premises) : Frame 837 493 265 256 := by
  have lo : Wall 837 493 265 := advance (b := 836) (by decide) (by decide) (w836 z).2.1 (by decide) (seed (h := 872) (Profile.pathBad 0 [1100] (by decide +kernel)) (by decide))
  have hi : Wall 837 494 256 := advance (b := 836) (by decide) (by decide) (weaken (E := 494) (w836 z).2.1 (by decide)) (by decide) (seed (h := 853) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 836) (w836 z).2.2 lo hi (by decide)

theorem w838 (z : Premises) : Frame 838 493 276 260 := by
  have lo : Wall 838 493 276 := advance (b := 837) (by decide) (by decide) (w837 z).1 (by decide) (seed (h := 895) (z.2.2.2.2.1.2.2.1) (by decide))
  have hi : Wall 838 494 260 := advance (b := 837) (by decide) (by decide) (w837 z).2.1 (by decide) (seed (h := 862) (Profile.pathBad 0 [1096] (by decide +kernel)) (by decide))
  exact extend (b := 837) (w837 z).2.2 lo hi (by decide)

theorem w839 (z : Premises) : Frame 839 494 269 259 := by
  have lo : Wall 839 494 269 := advance (b := 838) (by decide) (by decide) (w838 z).2.1 (by decide) (seed (h := 881) (Profile.pathBad 0 [1106] (by decide +kernel)) (by decide))
  have hi : Wall 839 495 259 := advance (b := 838) (by decide) (by decide) (weaken (E := 495) (w838 z).2.1 (by decide)) (by decide) (seed (h := 860) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 838) (w838 z).2.2 lo hi (by decide)

theorem w840 (z : Premises) : Frame 840 495 263 258 := by
  have lo : Wall 840 495 263 := advance (b := 839) (by decide) (by decide) (w839 z).2.1 (by decide) (seed (h := 869) (Profile.pathBad 0 [1101] (by decide +kernel)) (by decide))
  have hi : Wall 840 496 258 := advance (b := 839) (by decide) (by decide) (weaken (E := 496) (w839 z).2.1 (by decide)) (by decide) (seed (h := 858) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 839) (w839 z).2.2 lo hi (by decide)

theorem w841 (z : Premises) : Frame 841 495 275 258 := by
  have lo : Wall 841 495 275 := advance (b := 840) (by decide) (by decide) (w840 z).1 (by decide) (seed (h := 894) (Profile.pathBad 0 [1114] (by decide +kernel)) (by decide))
  have hi : Wall 841 496 258 := advance (b := 840) (by decide) (by decide) (w840 z).2.1 (by decide) (seed (h := 859) (Profile.pathBad 0 [1097] (by decide +kernel)) (by decide))
  exact extend (b := 840) (w840 z).2.2 lo hi (by decide)

theorem w842 (z : Premises) : Frame 842 496 266 257 := by
  have lo : Wall 842 496 266 := advance (b := 841) (by decide) (by decide) (w841 z).2.1 (by decide) (seed (h := 876) (Profile.pathBad 0 [1106] (by decide +kernel)) (by decide))
  have hi : Wall 842 497 257 := advance (b := 841) (by decide) (by decide) (weaken (E := 497) (w841 z).2.1 (by decide)) (by decide) (seed (h := 857) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 841) (w841 z).2.2 lo hi (by decide)

theorem w843 (z : Premises) : Frame 843 496 276 260 := by
  have lo : Wall 843 496 276 := advance (b := 842) (by decide) (by decide) (w842 z).1 (by decide) (seed (h := 897) (z.2.2.2.2.1.2.2.2.1) (by decide))
  have hi : Wall 843 497 260 := advance (b := 842) (by decide) (by decide) (w842 z).2.1 (by decide) (seed (h := 864) (Profile.pathBad 0 [1101] (by decide +kernel)) (by decide))
  exact extend (b := 842) (w842 z).2.2 lo hi (by decide)

theorem w844 (z : Premises) : Frame 844 497 269 259 := by
  have lo : Wall 844 497 269 := advance (b := 843) (by decide) (by decide) (w843 z).2.1 (by decide) (seed (h := 883) (Profile.pathBad 0 [1111] (by decide +kernel)) (by decide))
  have hi : Wall 844 498 259 := advance (b := 843) (by decide) (by decide) (weaken (E := 498) (w843 z).2.1 (by decide)) (by decide) (seed (h := 862) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 843) (w843 z).2.2 lo hi (by decide)

theorem w845 (z : Premises) : Frame 845 498 263 258 := by
  have lo : Wall 845 498 263 := advance (b := 844) (by decide) (by decide) (w844 z).2.1 (by decide) (seed (h := 871) (Profile.pathBad 0 [1106] (by decide +kernel)) (by decide))
  have hi : Wall 845 499 258 := advance (b := 844) (by decide) (by decide) (weaken (E := 499) (w844 z).2.1 (by decide)) (by decide) (seed (h := 860) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 844) (w844 z).2.2 lo hi (by decide)

theorem w846 (z : Premises) : Frame 846 498 274 259 := by
  have lo : Wall 846 498 274 := advance (b := 845) (by decide) (by decide) (w845 z).1 (by decide) (seed (h := 894) (Profile.pathBad 0 [1118] (by decide +kernel)) (by decide))
  have hi : Wall 846 499 259 := advance (b := 845) (by decide) (by decide) (w845 z).2.1 (by decide) (seed (h := 863) (Profile.pathBad 0 [1103] (by decide +kernel)) (by decide))
  exact extend (b := 845) (w845 z).2.2 lo hi (by decide)

theorem w847 (z : Premises) : Frame 847 499 266 258 := by
  have lo : Wall 847 499 266 := advance (b := 846) (by decide) (by decide) (w846 z).2.1 (by decide) (seed (h := 878) (Profile.pathBad 0 [1111] (by decide +kernel)) (by decide))
  have hi : Wall 847 500 258 := advance (b := 846) (by decide) (by decide) (weaken (E := 500) (w846 z).2.1 (by decide)) (by decide) (seed (h := 861) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 846) (w846 z).2.2 lo hi (by decide)

theorem w848 (z : Premises) : Frame 848 499 277 261 := by
  have lo : Wall 848 499 277 := advance (b := 847) (by decide) (by decide) (w847 z).1 (by decide) (seed (h := 901) (z.2.2.2.2.1.2.2.2.2) (by decide))
  have hi : Wall 848 500 261 := advance (b := 847) (by decide) (by decide) (w847 z).2.1 (by decide) (seed (h := 868) (Profile.pathBad 0 [1107] (by decide +kernel)) (by decide))
  exact extend (b := 847) (w847 z).2.2 lo hi (by decide)

theorem w849 (z : Premises) : Frame 849 500 270 260 := by
  have lo : Wall 849 500 270 := advance (b := 848) (by decide) (by decide) (w848 z).2.1 (by decide) (seed (h := 887) (Profile.pathBad 0 [1117] (by decide +kernel)) (by decide))
  have hi : Wall 849 501 260 := advance (b := 848) (by decide) (by decide) (weaken (E := 501) (w848 z).2.1 (by decide)) (by decide) (seed (h := 866) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 848) (w848 z).2.2 lo hi (by decide)

theorem w850 (z : Premises) : Frame 850 500 282 264 := by
  have lo : Wall 850 500 282 := advance (b := 849) (by decide) (by decide) (w849 z).1 (by decide) (seed (h := 912) (z.2.2.2.2.2.1.1.1) (by decide))
  have hi : Wall 850 501 264 := advance (b := 849) (by decide) (by decide) (w849 z).2.1 (by decide) (seed (h := 875) (Profile.pathBad 0 [1112] (by decide +kernel)) (by decide))
  exact extend (b := 849) (w849 z).2.2 lo hi (by decide)

theorem w851 (z : Premises) : Frame 851 501 274 263 := by
  have lo : Wall 851 501 274 := advance (b := 850) (by decide) (by decide) (w850 z).2.1 (by decide) (seed (h := 896) (Profile.pathBad 0 [1123] (by decide +kernel)) (by decide))
  have hi : Wall 851 502 263 := advance (b := 850) (by decide) (by decide) (weaken (E := 502) (w850 z).2.1 (by decide)) (by decide) (seed (h := 873) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 850) (w850 z).2.2 lo hi (by decide)

theorem w852 (z : Premises) : Frame 852 502 267 262 := by
  have lo : Wall 852 502 267 := advance (b := 851) (by decide) (by decide) (w851 z).2.1 (by decide) (seed (h := 882) (Profile.pathBad 0 [1117] (by decide +kernel)) (by decide))
  have hi : Wall 852 503 262 := advance (b := 851) (by decide) (by decide) (weaken (E := 503) (w851 z).2.1 (by decide)) (by decide) (seed (h := 871) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 851) (w851 z).2.2 lo hi (by decide)

theorem w853 (z : Premises) : Frame 853 502 280 262 := by
  have lo : Wall 853 502 280 := advance (b := 852) (by decide) (by decide) (w852 z).1 (by decide) (seed (h := 909) (Profile.pathBad 0 [1131, 1129] (by decide +kernel)) (by decide))
  have hi : Wall 853 503 262 := advance (b := 852) (by decide) (by decide) (w852 z).2.1 (by decide) (seed (h := 872) (Profile.pathBad 0 [1113] (by decide +kernel)) (by decide))
  exact extend (b := 852) (w852 z).2.2 lo hi (by decide)

theorem w854 (z : Premises) : Frame 854 503 270 261 := by
  have lo : Wall 854 503 270 := advance (b := 853) (by decide) (by decide) (w853 z).2.1 (by decide) (seed (h := 889) (Profile.pathBad 0 [1122] (by decide +kernel)) (by decide))
  have hi : Wall 854 504 261 := advance (b := 853) (by decide) (by decide) (weaken (E := 504) (w853 z).2.1 (by decide)) (by decide) (seed (h := 870) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 853) (w853 z).2.2 lo hi (by decide)

theorem w855 (z : Premises) : Frame 855 503 280 265 := by
  have lo : Wall 855 503 280 := advance (b := 854) (by decide) (by decide) (w854 z).1 (by decide) (seed (h := 910) (z.2.2.2.2.2.1.1.2) (by decide))
  have hi : Wall 855 504 265 := advance (b := 854) (by decide) (by decide) (w854 z).2.1 (by decide) (seed (h := 879) (Profile.pathBad 0 [1118] (by decide +kernel)) (by decide))
  exact extend (b := 854) (w854 z).2.2 lo hi (by decide)

theorem w856 (z : Premises) : Frame 856 504 274 264 := by
  have lo : Wall 856 504 274 := advance (b := 855) (by decide) (by decide) (w855 z).2.1 (by decide) (seed (h := 898) (Profile.pathBad 0 [1128] (by decide +kernel)) (by decide))
  have hi : Wall 856 505 264 := advance (b := 855) (by decide) (by decide) (weaken (E := 505) (w855 z).2.1 (by decide)) (by decide) (seed (h := 877) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 855) (w855 z).2.2 lo hi (by decide)

theorem w857 (z : Premises) : Frame 857 505 267 263 := by
  have lo : Wall 857 505 267 := advance (b := 856) (by decide) (by decide) (w856 z).2.1 (by decide) (seed (h := 884) (Profile.pathBad 0 [1122] (by decide +kernel)) (by decide))
  have hi : Wall 857 506 263 := advance (b := 856) (by decide) (by decide) (weaken (E := 506) (w856 z).2.1 (by decide)) (by decide) (seed (h := 875) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 856) (w856 z).2.2 lo hi (by decide)

theorem w858 (z : Premises) : Frame 858 505 279 263 := by
  have lo : Wall 858 505 279 := advance (b := 857) (by decide) (by decide) (w857 z).1 (by decide) (seed (h := 909) (Profile.pathBad 0 [1135] (by decide +kernel)) (by decide))
  have hi : Wall 858 506 263 := advance (b := 857) (by decide) (by decide) (w857 z).2.1 (by decide) (seed (h := 876) (Profile.pathBad 0 [1119] (by decide +kernel)) (by decide))
  exact extend (b := 857) (w857 z).2.2 lo hi (by decide)

theorem w859 (z : Premises) : Frame 859 506 271 262 := by
  have lo : Wall 859 506 271 := advance (b := 858) (by decide) (by decide) (w858 z).2.1 (by decide) (seed (h := 893) (Profile.pathBad 0 [1128] (by decide +kernel)) (by decide))
  have hi : Wall 859 507 262 := advance (b := 858) (by decide) (by decide) (weaken (E := 507) (w858 z).2.1 (by decide)) (by decide) (seed (h := 874) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 858) (w858 z).2.2 lo hi (by decide)

theorem w860 (z : Premises) : Frame 860 506 281 265 := by
  have lo : Wall 860 506 281 := advance (b := 859) (by decide) (by decide) (w859 z).1 (by decide) (seed (h := 914) (z.2.2.2.2.2.1.2.1) (by decide))
  have hi : Wall 860 507 265 := advance (b := 859) (by decide) (by decide) (w859 z).2.1 (by decide) (seed (h := 881) (Profile.pathBad 0 [1123] (by decide +kernel)) (by decide))
  exact extend (b := 859) (w859 z).2.2 lo hi (by decide)

theorem w861 (z : Premises) : Frame 861 507 274 264 := by
  have lo : Wall 861 507 274 := advance (b := 860) (by decide) (by decide) (w860 z).2.1 (by decide) (seed (h := 900) (Profile.pathBad 0 [1133] (by decide +kernel)) (by decide))
  have hi : Wall 861 508 264 := advance (b := 860) (by decide) (by decide) (weaken (E := 508) (w860 z).2.1 (by decide)) (by decide) (seed (h := 879) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 860) (w860 z).2.2 lo hi (by decide)

theorem w862 (z : Premises) : Frame 862 508 268 263 := by
  have lo : Wall 862 508 268 := advance (b := 861) (by decide) (by decide) (w861 z).2.1 (by decide) (seed (h := 888) (Profile.pathBad 0 [1128] (by decide +kernel)) (by decide))
  have hi : Wall 862 509 263 := advance (b := 861) (by decide) (by decide) (weaken (E := 509) (w861 z).2.1 (by decide)) (by decide) (seed (h := 877) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 861) (w861 z).2.2 lo hi (by decide)

theorem w863 (z : Premises) : Frame 863 508 279 264 := by
  have lo : Wall 863 508 279 := advance (b := 862) (by decide) (by decide) (w862 z).1 (by decide) (seed (h := 911) (Profile.pathBad 0 [1140] (by decide +kernel)) (by decide))
  have hi : Wall 863 509 264 := advance (b := 862) (by decide) (by decide) (w862 z).2.1 (by decide) (seed (h := 880) (Profile.pathBad 0 [1125] (by decide +kernel)) (by decide))
  exact extend (b := 862) (w862 z).2.2 lo hi (by decide)

theorem w864 (z : Premises) : Frame 864 509 271 263 := by
  have lo : Wall 864 509 271 := advance (b := 863) (by decide) (by decide) (w863 z).2.1 (by decide) (seed (h := 895) (Profile.pathBad 0 [1133] (by decide +kernel)) (by decide))
  have hi : Wall 864 510 263 := advance (b := 863) (by decide) (by decide) (weaken (E := 510) (w863 z).2.1 (by decide)) (by decide) (seed (h := 878) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 863) (w863 z).2.2 lo hi (by decide)

theorem w865 (z : Premises) : Frame 865 509 286 266 := by
  have lo : Wall 865 509 286 := advance (b := 864) (by decide) (by decide) (w864 z).1 (by decide) (seed (h := 926) (Profile.pathBad 0 [1149, 1147] (by decide +kernel)) (by decide))
  have hi : Wall 865 510 266 := advance (b := 864) (by decide) (by decide) (w864 z).2.1 (by decide) (seed (h := 885) (Profile.pathBad 0 [1129] (by decide +kernel)) (by decide))
  exact extend (b := 864) (w864 z).2.2 lo hi (by decide)

theorem w866 (z : Premises) : Frame 866 510 274 265 := by
  have lo : Wall 866 510 274 := advance (b := 865) (by decide) (by decide) (w865 z).2.1 (by decide) (seed (h := 902) (Profile.pathBad 0 [1138] (by decide +kernel)) (by decide))
  have hi : Wall 866 511 265 := advance (b := 865) (by decide) (by decide) (weaken (E := 511) (w865 z).2.1 (by decide)) (by decide) (seed (h := 883) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 865) (w865 z).2.2 lo hi (by decide)

theorem w867 (z : Premises) : Frame 867 510 285 269 := by
  have lo : Wall 867 510 285 := advance (b := 866) (by decide) (by decide) (w866 z).1 (by decide) (seed (h := 925) (z.2.2.2.2.2.1.2.2.1) (by decide))
  have hi : Wall 867 511 269 := advance (b := 866) (by decide) (by decide) (w866 z).2.1 (by decide) (seed (h := 892) (Profile.pathBad 0 [1134] (by decide +kernel)) (by decide))
  exact extend (b := 866) (w866 z).2.2 lo hi (by decide)

theorem w868 (z : Premises) : Frame 868 511 278 268 := by
  have lo : Wall 868 511 278 := advance (b := 867) (by decide) (by decide) (w867 z).2.1 (by decide) (seed (h := 911) (Profile.pathBad 0 [1144] (by decide +kernel)) (by decide))
  have hi : Wall 868 512 268 := advance (b := 867) (by decide) (by decide) (weaken (E := 512) (w867 z).2.1 (by decide)) (by decide) (seed (h := 890) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 867) (w867 z).2.2 lo hi (by decide)

theorem w869 (z : Premises) : Frame 869 512 272 267 := by
  have lo : Wall 869 512 272 := advance (b := 868) (by decide) (by decide) (w868 z).2.1 (by decide) (seed (h := 899) (Profile.pathBad 0 [1139] (by decide +kernel)) (by decide))
  have hi : Wall 869 513 267 := advance (b := 868) (by decide) (by decide) (weaken (E := 513) (w868 z).2.1 (by decide)) (by decide) (seed (h := 888) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 868) (w868 z).2.2 lo hi (by decide)

theorem w870 (z : Premises) : Frame 870 512 284 267 := by
  have lo : Wall 870 512 284 := advance (b := 869) (by decide) (by decide) (w869 z).1 (by decide) (seed (h := 924) (Profile.pathBad 0 [1152] (by decide +kernel)) (by decide))
  have hi : Wall 870 513 267 := advance (b := 869) (by decide) (by decide) (w869 z).2.1 (by decide) (seed (h := 889) (Profile.pathBad 0 [1135] (by decide +kernel)) (by decide))
  exact extend (b := 869) (w869 z).2.2 lo hi (by decide)

theorem w871 (z : Premises) : Frame 871 513 275 266 := by
  have lo : Wall 871 513 275 := advance (b := 870) (by decide) (by decide) (w870 z).2.1 (by decide) (seed (h := 906) (Profile.pathBad 0 [1144] (by decide +kernel)) (by decide))
  have hi : Wall 871 514 266 := advance (b := 870) (by decide) (by decide) (weaken (E := 514) (w870 z).2.1 (by decide)) (by decide) (seed (h := 887) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 870) (w870 z).2.2 lo hi (by decide)

theorem w872 (z : Premises) : Frame 872 513 285 270 := by
  have lo : Wall 872 513 285 := advance (b := 871) (by decide) (by decide) (w871 z).1 (by decide) (seed (h := 927) (z.2.2.2.2.2.1.2.2.2) (by decide))
  have hi : Wall 872 514 270 := advance (b := 871) (by decide) (by decide) (w871 z).2.1 (by decide) (seed (h := 896) (Profile.pathBad 0 [1140] (by decide +kernel)) (by decide))
  exact extend (b := 871) (w871 z).2.2 lo hi (by decide)

theorem w873 (z : Premises) : Frame 873 514 279 269 := by
  have lo : Wall 873 514 279 := advance (b := 872) (by decide) (by decide) (w872 z).2.1 (by decide) (seed (h := 915) (Profile.pathBad 0 [1150] (by decide +kernel)) (by decide))
  have hi : Wall 873 515 269 := advance (b := 872) (by decide) (by decide) (weaken (E := 515) (w872 z).2.1 (by decide)) (by decide) (seed (h := 894) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 872) (w872 z).2.2 lo hi (by decide)

theorem w874 (z : Premises) : Frame 874 515 272 268 := by
  have lo : Wall 874 515 272 := advance (b := 873) (by decide) (by decide) (w873 z).2.1 (by decide) (seed (h := 901) (Profile.pathBad 0 [1144] (by decide +kernel)) (by decide))
  have hi : Wall 874 516 268 := advance (b := 873) (by decide) (by decide) (weaken (E := 516) (w873 z).2.1 (by decide)) (by decide) (seed (h := 892) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 873) (w873 z).2.2 lo hi (by decide)

theorem w875 (z : Premises) : Frame 875 515 283 268 := by
  have lo : Wall 875 515 283 := advance (b := 874) (by decide) (by decide) (w874 z).1 (by decide) (seed (h := 924) (Profile.pathBad 0 [1156] (by decide +kernel)) (by decide))
  have hi : Wall 875 516 268 := advance (b := 874) (by decide) (by decide) (w874 z).2.1 (by decide) (seed (h := 893) (Profile.pathBad 0 [1141] (by decide +kernel)) (by decide))
  exact extend (b := 874) (w874 z).2.2 lo hi (by decide)

theorem w876 (z : Premises) : Frame 876 516 275 267 := by
  have lo : Wall 876 516 275 := advance (b := 875) (by decide) (by decide) (w875 z).2.1 (by decide) (seed (h := 908) (Profile.pathBad 0 [1149] (by decide +kernel)) (by decide))
  have hi : Wall 876 517 267 := advance (b := 875) (by decide) (by decide) (weaken (E := 517) (w875 z).2.1 (by decide)) (by decide) (seed (h := 891) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 875) (w875 z).2.2 lo hi (by decide)

theorem w877 (z : Premises) : Frame 877 516 287 270 := by
  have lo : Wall 877 516 287 := advance (b := 876) (by decide) (by decide) (w876 z).1 (by decide) (seed (h := 933) (z.2.2.2.2.2.2.1.1) (by decide))
  have hi : Wall 877 517 270 := advance (b := 876) (by decide) (by decide) (w876 z).2.1 (by decide) (seed (h := 898) (Profile.pathBad 0 [1145] (by decide +kernel)) (by decide))
  exact extend (b := 876) (w876 z).2.2 lo hi (by decide)

theorem w878 (z : Premises) : Frame 878 517 279 269 := by
  have lo : Wall 878 517 279 := advance (b := 877) (by decide) (by decide) (w877 z).2.1 (by decide) (seed (h := 917) (Profile.pathBad 0 [1155] (by decide +kernel)) (by decide))
  have hi : Wall 878 518 269 := advance (b := 877) (by decide) (by decide) (weaken (E := 518) (w877 z).2.1 (by decide)) (by decide) (seed (h := 896) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 877) (w877 z).2.2 lo hi (by decide)

theorem w879 (z : Premises) : Frame 879 518 273 268 := by
  have lo : Wall 879 518 273 := advance (b := 878) (by decide) (by decide) (w878 z).2.1 (by decide) (seed (h := 905) (Profile.pathBad 0 [1150] (by decide +kernel)) (by decide))
  have hi : Wall 879 519 268 := advance (b := 878) (by decide) (by decide) (weaken (E := 519) (w878 z).2.1 (by decide)) (by decide) (seed (h := 894) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 878) (w878 z).2.2 lo hi (by decide)

theorem w880 (z : Premises) : Frame 880 518 283 269 := by
  have lo : Wall 880 518 283 := advance (b := 879) (by decide) (by decide) (w879 z).1 (by decide) (seed (h := 926) (Profile.pathBad 0 [1161] (by decide +kernel)) (by decide))
  have hi : Wall 880 519 269 := advance (b := 879) (by decide) (by decide) (w879 z).2.1 (by decide) (seed (h := 897) (Profile.pathBad 0 [1147] (by decide +kernel)) (by decide))
  exact extend (b := 879) (w879 z).2.2 lo hi (by decide)

theorem w881 (z : Premises) : Frame 881 519 276 268 := by
  have lo : Wall 881 519 276 := advance (b := 880) (by decide) (by decide) (w880 z).2.1 (by decide) (seed (h := 912) (Profile.pathBad 0 [1155] (by decide +kernel)) (by decide))
  have hi : Wall 881 520 268 := advance (b := 880) (by decide) (by decide) (weaken (E := 520) (w880 z).2.1 (by decide)) (by decide) (seed (h := 895) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 880) (w880 z).2.2 lo hi (by decide)

theorem w882 (z : Premises) : Frame 882 519 289 271 := by
  have lo : Wall 882 519 289 := advance (b := 881) (by decide) (by decide) (w881 z).1 (by decide) (seed (h := 939) (Profile.pathBad 0 [1169, 1167] (by decide +kernel)) (by decide))
  have hi : Wall 882 520 271 := advance (b := 881) (by decide) (by decide) (w881 z).2.1 (by decide) (seed (h := 902) (Profile.pathBad 0 [1151] (by decide +kernel)) (by decide))
  exact extend (b := 881) (w881 z).2.2 lo hi (by decide)

theorem w883 (z : Premises) : Frame 883 520 279 270 := by
  have lo : Wall 883 520 279 := advance (b := 882) (by decide) (by decide) (w882 z).2.1 (by decide) (seed (h := 919) (Profile.pathBad 0 [1160] (by decide +kernel)) (by decide))
  have hi : Wall 883 521 270 := advance (b := 882) (by decide) (by decide) (weaken (E := 521) (w882 z).2.1 (by decide)) (by decide) (seed (h := 900) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 882) (w882 z).2.2 lo hi (by decide)

theorem w884 (z : Premises) : Frame 884 520 289 274 := by
  have lo : Wall 884 520 289 := advance (b := 883) (by decide) (by decide) (w883 z).1 (by decide) (seed (h := 940) (z.2.2.2.2.2.2.1.2.1) (by decide))
  have hi : Wall 884 521 274 := advance (b := 883) (by decide) (by decide) (w883 z).2.1 (by decide) (seed (h := 909) (Profile.pathBad 0 [1156] (by decide +kernel)) (by decide))
  exact extend (b := 883) (w883 z).2.2 lo hi (by decide)

theorem w885 (z : Premises) : Frame 885 521 283 273 := by
  have lo : Wall 885 521 283 := advance (b := 884) (by decide) (by decide) (w884 z).2.1 (by decide) (seed (h := 928) (Profile.pathBad 0 [1166] (by decide +kernel)) (by decide))
  have hi : Wall 885 522 273 := advance (b := 884) (by decide) (by decide) (weaken (E := 522) (w884 z).2.1 (by decide)) (by decide) (seed (h := 907) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 884) (w884 z).2.2 lo hi (by decide)

theorem w886 (z : Premises) : Frame 886 522 277 272 := by
  have lo : Wall 886 522 277 := advance (b := 885) (by decide) (by decide) (w885 z).2.1 (by decide) (seed (h := 916) (Profile.pathBad 0 [1161] (by decide +kernel)) (by decide))
  have hi : Wall 886 523 272 := advance (b := 885) (by decide) (by decide) (weaken (E := 523) (w885 z).2.1 (by decide)) (by decide) (seed (h := 905) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 885) (w885 z).2.2 lo hi (by decide)

theorem w887 (z : Premises) : Frame 887 522 288 272 := by
  have lo : Wall 887 522 288 := advance (b := 886) (by decide) (by decide) (w886 z).1 (by decide) (seed (h := 939) (Profile.pathBad 0 [1173] (by decide +kernel)) (by decide))
  have hi : Wall 887 523 272 := advance (b := 886) (by decide) (by decide) (w886 z).2.1 (by decide) (seed (h := 906) (Profile.pathBad 0 [1157] (by decide +kernel)) (by decide))
  exact extend (b := 886) (w886 z).2.2 lo hi (by decide)

theorem w888 (z : Premises) : Frame 888 523 280 271 := by
  have lo : Wall 888 523 280 := advance (b := 887) (by decide) (by decide) (w887 z).2.1 (by decide) (seed (h := 923) (Profile.pathBad 0 [1166] (by decide +kernel)) (by decide))
  have hi : Wall 888 524 271 := advance (b := 887) (by decide) (by decide) (weaken (E := 524) (w887 z).2.1 (by decide)) (by decide) (seed (h := 904) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 887) (w887 z).2.2 lo hi (by decide)

theorem w889 (z : Premises) : Frame 889 523 291 275 := by
  have lo : Wall 889 523 291 := advance (b := 888) (by decide) (by decide) (w888 z).1 (by decide) (seed (h := 946) (z.2.2.2.2.2.2.1.2.2) (by decide))
  have hi : Wall 889 524 275 := advance (b := 888) (by decide) (by decide) (w888 z).2.1 (by decide) (seed (h := 913) (Profile.pathBad 0 [1162] (by decide +kernel)) (by decide))
  exact extend (b := 888) (w888 z).2.2 lo hi (by decide)

theorem w890 (z : Premises) : Frame 890 524 283 274 := by
  have lo : Wall 890 524 283 := advance (b := 889) (by decide) (by decide) (w889 z).2.1 (by decide) (seed (h := 930) (Profile.pathBad 0 [1171] (by decide +kernel)) (by decide))
  have hi : Wall 890 525 274 := advance (b := 889) (by decide) (by decide) (weaken (E := 525) (w889 z).2.1 (by decide)) (by decide) (seed (h := 911) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 889) (w889 z).2.2 lo hi (by decide)

theorem w891 (z : Premises) : Frame 891 525 277 273 := by
  have lo : Wall 891 525 277 := advance (b := 890) (by decide) (by decide) (w890 z).2.1 (by decide) (seed (h := 918) (Profile.pathBad 0 [1166] (by decide +kernel)) (by decide))
  have hi : Wall 891 526 273 := advance (b := 890) (by decide) (by decide) (weaken (E := 526) (w890 z).2.1 (by decide)) (by decide) (seed (h := 909) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 890) (w890 z).2.2 lo hi (by decide)

theorem w892 (z : Premises) : Frame 892 525 288 273 := by
  have lo : Wall 892 525 288 := advance (b := 891) (by decide) (by decide) (w891 z).1 (by decide) (seed (h := 941) (Profile.pathBad 0 [1178] (by decide +kernel)) (by decide))
  have hi : Wall 892 526 273 := advance (b := 891) (by decide) (by decide) (w891 z).2.1 (by decide) (seed (h := 910) (Profile.pathBad 0 [1163] (by decide +kernel)) (by decide))
  exact extend (b := 891) (w891 z).2.2 lo hi (by decide)

theorem w893 (z : Premises) : Frame 893 526 280 272 := by
  have lo : Wall 893 526 280 := advance (b := 892) (by decide) (by decide) (w892 z).2.1 (by decide) (seed (h := 925) (Profile.pathBad 0 [1171] (by decide +kernel)) (by decide))
  have hi : Wall 893 527 272 := advance (b := 892) (by decide) (by decide) (weaken (E := 527) (w892 z).2.1 (by decide)) (by decide) (seed (h := 908) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 892) (w892 z).2.2 lo hi (by decide)

theorem w894 (z : Premises) : Frame 894 526 295 275 := by
  have lo : Wall 894 526 295 := advance (b := 893) (by decide) (by decide) (w893 z).1 (by decide) (seed (h := 956) (Profile.pathBad 0 [1187, 1185] (by decide +kernel)) (by decide))
  have hi : Wall 894 527 275 := advance (b := 893) (by decide) (by decide) (w893 z).2.1 (by decide) (seed (h := 915) (Profile.pathBad 0 [1167] (by decide +kernel)) (by decide))
  exact extend (b := 893) (w893 z).2.2 lo hi (by decide)

theorem w895 (z : Premises) : Frame 895 527 284 274 := by
  have lo : Wall 895 527 284 := advance (b := 894) (by decide) (by decide) (w894 z).2.1 (by decide) (seed (h := 934) (Profile.pathBad 0 [1177] (by decide +kernel)) (by decide))
  have hi : Wall 895 528 274 := advance (b := 894) (by decide) (by decide) (weaken (E := 528) (w894 z).2.1 (by decide)) (by decide) (seed (h := 913) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 894) (w894 z).2.2 lo hi (by decide)

theorem w896 (z : Premises) : Frame 896 528 278 273 := by
  have lo : Wall 896 528 278 := advance (b := 895) (by decide) (by decide) (w895 z).2.1 (by decide) (seed (h := 922) (Profile.pathBad 0 [1172] (by decide +kernel)) (by decide))
  have hi : Wall 896 529 273 := advance (b := 895) (by decide) (by decide) (weaken (E := 529) (w895 z).2.1 (by decide)) (by decide) (seed (h := 911) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 895) (w895 z).2.2 lo hi (by decide)

theorem w897 (z : Premises) : Frame 897 528 288 274 := by
  have lo : Wall 897 528 288 := advance (b := 896) (by decide) (by decide) (w896 z).1 (by decide) (seed (h := 943) (Profile.pathBad 0 [1183] (by decide +kernel)) (by decide))
  have hi : Wall 897 529 274 := advance (b := 896) (by decide) (by decide) (w896 z).2.1 (by decide) (seed (h := 914) (Profile.pathBad 0 [1169] (by decide +kernel)) (by decide))
  exact extend (b := 896) (w896 z).2.2 lo hi (by decide)

theorem w898 (z : Premises) : Frame 898 529 281 273 := by
  have lo : Wall 898 529 281 := advance (b := 897) (by decide) (by decide) (w897 z).2.1 (by decide) (seed (h := 929) (Profile.pathBad 0 [1177] (by decide +kernel)) (by decide))
  have hi : Wall 898 530 273 := advance (b := 897) (by decide) (by decide) (weaken (E := 530) (w897 z).2.1 (by decide)) (by decide) (seed (h := 912) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 897) (w897 z).2.2 lo hi (by decide)

theorem w899 (z : Premises) : Frame 899 529 293 276 := by
  have lo : Wall 899 529 293 := advance (b := 898) (by decide) (by decide) (w898 z).1 (by decide) (seed (h := 954) (Profile.pathBad 0 [1190] (by decide +kernel)) (by decide))
  have hi : Wall 899 530 276 := advance (b := 898) (by decide) (by decide) (w898 z).2.1 (by decide) (seed (h := 919) (Profile.pathBad 0 [1173] (by decide +kernel)) (by decide))
  exact extend (b := 898) (w898 z).2.2 lo hi (by decide)

theorem w900 (z : Premises) : Frame 900 530 284 275 := by
  have lo : Wall 900 530 284 := advance (b := 899) (by decide) (by decide) (w899 z).2.1 (by decide) (seed (h := 936) (Profile.pathBad 0 [1182] (by decide +kernel)) (by decide))
  have hi : Wall 900 531 275 := advance (b := 899) (by decide) (by decide) (weaken (E := 531) (w899 z).2.1 (by decide)) (by decide) (seed (h := 917) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 899) (w899 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
