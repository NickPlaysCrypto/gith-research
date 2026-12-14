import Band100
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w101 (z : Premises) : Frame 101 60 34 31 := by
  have lo : Wall 101 60 34 := advance (b := 100) (by decide) (by decide) (w100 z).2.1 (by decide) (seed (h := 107) (Small.p2231) (by decide))
  have hi : Wall 101 61 31 := advance (b := 100) (by decide) (by decide) (weaken (E := 61) (w100 z).2.1 (by decide)) (by decide) (seed (h := 100) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 100) (w100 z).2.2 lo hi (by decide)

theorem w102 (z : Premises) : Frame 102 60 37 34 := by
  have lo : Wall 102 60 37 := advance (b := 101) (by decide) (by decide) (w101 z).1 (by decide) (seed (h := 114) (z.1.1.1.1.1.2.2.2.1) (by decide))
  have hi : Wall 102 61 34 := advance (b := 101) (by decide) (by decide) (w101 z).2.1 (by decide) (seed (h := 107) (Small.p2171) (by decide))
  exact extend (b := 101) (w101 z).2.2 lo hi (by decide)

theorem w103 (z : Premises) : Frame 103 61 35 33 := by
  have lo : Wall 103 61 35 := advance (b := 102) (by decide) (by decide) (w102 z).2.1 (by decide) (seed (h := 110) (Compact.p14213) (by decide))
  have hi : Wall 103 62 33 := advance (b := 102) (by decide) (by decide) (weaken (E := 62) (w102 z).2.1 (by decide)) (by decide) (seed (h := 105) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 102) (w102 z).2.2 lo hi (by decide)

theorem w104 (z : Premises) : Frame 104 62 35 32 := by
  have lo : Wall 104 62 35 := advance (b := 103) (by decide) (by decide) (w103 z).2.1 (by decide) (seed (h := 110) (Small.p2247) (by decide))
  have hi : Wall 104 63 32 := advance (b := 103) (by decide) (by decide) (weaken (E := 63) (w103 z).2.1 (by decide)) (by decide) (seed (h := 103) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 103) (w103 z).2.2 lo hi (by decide)

theorem w105 (z : Premises) : Frame 105 62 37 33 := by
  have lo : Wall 105 62 37 := advance (b := 104) (by decide) (by decide) (w104 z).1 (by decide) (seed (h := 115) (z.1.1.1.1.1.2.2.2.2) (by decide))
  have hi : Wall 105 63 33 := advance (b := 104) (by decide) (by decide) (w104 z).2.1 (by decide) (seed (h := 106) (Profile.pathBad 0 [136] (by decide +kernel)) (by decide))
  exact extend (b := 104) (w104 z).2.2 lo hi (by decide)

theorem w106 (z : Premises) : Frame 106 63 36 32 := by
  have lo : Wall 106 63 36 := advance (b := 105) (by decide) (by decide) (w105 z).2.1 (by decide) (seed (h := 113) (Compact.p14884) (by decide))
  have hi : Wall 106 64 32 := advance (b := 105) (by decide) (by decide) (weaken (E := 64) (w105 z).2.1 (by decide)) (by decide) (seed (h := 104) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 105) (w105 z).2.2 lo hi (by decide)

theorem w107 (z : Premises) : Frame 107 63 42 33 := by
  have lo : Wall 107 63 42 := advance (b := 106) (by decide) (by decide) (w106 z).1 (by decide) (seed (h := 126) (z.1.1.1.1.2.1.1.1) (by decide))
  have hi : Wall 107 64 33 := advance (b := 106) (by decide) (by decide) (w106 z).2.1 (by decide) (seed (h := 107) (Small.p2397) (by decide))
  exact extend (b := 106) (w106 z).2.2 lo hi (by decide)

theorem w108 (z : Premises) : Frame 108 64 36 32 := by
  have lo : Wall 108 64 36 := advance (b := 107) (by decide) (by decide) (w107 z).2.1 (by decide) (seed (h := 114) (Compact.p15595) (by decide))
  have hi : Wall 108 65 32 := advance (b := 107) (by decide) (by decide) (weaken (E := 65) (w107 z).2.1 (by decide)) (by decide) (seed (h := 105) (Profile.pathBad 0 [138] (by decide +kernel)) (by decide))
  exact extend (b := 107) (w107 z).2.2 lo hi (by decide)

theorem w109 (z : Premises) : Frame 109 65 36 31 := by
  have lo : Wall 109 65 36 := advance (b := 108) (by decide) (by decide) (w108 z).2.1 (by decide) (seed (h := 114) (Small.p2517) (by decide))
  have hi : Wall 109 66 31 := advance (b := 108) (by decide) (by decide) (weaken (E := 66) (w108 z).2.1 (by decide)) (by decide) (seed (h := 103) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 108) (w108 z).2.2 lo hi (by decide)

theorem w110 (z : Premises) : Frame 110 65 38 34 := by
  have lo : Wall 110 65 38 := advance (b := 109) (by decide) (by decide) (w109 z).1 (by decide) (seed (h := 119) (z.1.1.1.1.2.1.1.2) (by decide))
  have hi : Wall 110 66 34 := advance (b := 109) (by decide) (by decide) (w109 z).2.1 (by decide) (seed (h := 110) (Profile.pathBad 0 [142] (by decide +kernel)) (by decide))
  exact extend (b := 109) (w109 z).2.2 lo hi (by decide)

theorem w111 (z : Premises) : Frame 111 66 37 33 := by
  have lo : Wall 111 66 37 := advance (b := 110) (by decide) (by decide) (w110 z).2.1 (by decide) (seed (h := 117) (Small.p2701) (by decide))
  have hi : Wall 111 67 33 := advance (b := 110) (by decide) (by decide) (weaken (E := 67) (w110 z).2.1 (by decide)) (by decide) (seed (h := 108) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 110) (w110 z).2.2 lo hi (by decide)

theorem w112 (z : Premises) : Frame 112 66 41 34 := by
  have lo : Wall 112 66 41 := advance (b := 111) (by decide) (by decide) (w111 z).1 (by decide) (seed (h := 126) (z.1.1.1.1.2.1.2.1) (by decide))
  have hi : Wall 112 67 34 := advance (b := 111) (by decide) (by decide) (w111 z).2.1 (by decide) (seed (h := 111) (Small.p2614) (by decide))
  exact extend (b := 111) (w111 z).2.2 lo hi (by decide)

theorem w113 (z : Premises) : Frame 113 67 38 33 := by
  have lo : Wall 113 67 38 := advance (b := 112) (by decide) (by decide) (w112 z).2.1 (by decide) (seed (h := 120) (Compact.p16541) (by decide))
  have hi : Wall 113 68 33 := advance (b := 112) (by decide) (by decide) (weaken (E := 68) (w112 z).2.1 (by decide)) (by decide) (seed (h := 109) (Profile.pathBad 0 [144] (by decide +kernel)) (by decide))
  exact extend (b := 112) (w112 z).2.2 lo hi (by decide)

theorem w114 (z : Premises) : Frame 114 68 38 32 := by
  have lo : Wall 114 68 38 := advance (b := 113) (by decide) (by decide) (w113 z).2.1 (by decide) (seed (h := 120) (Small.p2710) (by decide))
  have hi : Wall 114 69 32 := advance (b := 113) (by decide) (by decide) (weaken (E := 69) (w113 z).2.1 (by decide)) (by decide) (seed (h := 107) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 113) (w113 z).2.2 lo hi (by decide)

theorem w115 (z : Premises) : Frame 115 68 40 35 := by
  have lo : Wall 115 68 40 := advance (b := 114) (by decide) (by decide) (w114 z).1 (by decide) (seed (h := 125) (z.1.1.1.1.2.1.2.2.1) (by decide))
  have hi : Wall 115 69 35 := advance (b := 114) (by decide) (by decide) (w114 z).2.1 (by decide) (seed (h := 114) (Profile.pathBad 0 [148] (by decide +kernel)) (by decide))
  exact extend (b := 114) (w114 z).2.2 lo hi (by decide)

theorem w116 (z : Premises) : Frame 116 69 39 34 := by
  have lo : Wall 116 69 39 := advance (b := 115) (by decide) (by decide) (w115 z).2.1 (by decide) (seed (h := 123) (Small.p2876) (by decide))
  have hi : Wall 116 70 34 := advance (b := 115) (by decide) (by decide) (weaken (E := 70) (w115 z).2.1 (by decide)) (by decide) (seed (h := 112) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 115) (w115 z).2.2 lo hi (by decide)

theorem w117 (z : Premises) : Frame 117 69 42 39 := by
  have lo : Wall 117 69 42 := advance (b := 116) (by decide) (by decide) (w116 z).1 (by decide) (seed (h := 130) (z.1.1.1.1.2.1.2.2.2) (by decide))
  have hi : Wall 117 70 39 := advance (b := 116) (by decide) (by decide) (w116 z).2.1 (by decide) (seed (h := 123) (Small.p2819) (by decide))
  exact extend (b := 116) (w116 z).2.2 lo hi (by decide)

theorem w118 (z : Premises) : Frame 118 70 40 39 := by
  have lo : Wall 118 70 40 := advance (b := 117) (by decide) (by decide) (w117 z).2.1 (by decide) (seed (h := 126) (Compact.p17847) (by decide))
  have hi : Wall 118 71 39 := carry (b := 117) (D := 70) (by decide) (by decide) (by decide) (w117 z).2.1
  exact extend (b := 117) (w117 z).2.2 lo hi (by decide)

theorem w119 (z : Premises) : Frame 119 70 47 40 := by
  have lo : Wall 119 70 47 := advance (b := 118) (by decide) (by decide) (w118 z).1 (by decide) (seed (h := 141) (z.1.1.1.1.2.2.1.1) (by decide))
  have hi : Wall 119 71 40 := advance (b := 118) (by decide) (by decide) (w118 z).2.1 (by decide) (seed (h := 126) (Small.p2885) (by decide))
  exact extend (b := 118) (w118 z).2.2 lo hi (by decide)

theorem w120 (z : Premises) : Frame 120 71 47 39 := by
  have lo : Wall 120 71 47 := carry (b := 119) (D := 70) (by decide) (by decide) (by decide) (w119 z).1
  have hi : Wall 120 72 39 := advance (b := 119) (by decide) (by decide) (weaken (E := 72) (w119 z).2.1 (by decide)) (by decide) (seed (h := 124) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 119) (w119 z).2.2 lo hi (by decide)

theorem w121 (z : Premises) : Frame 121 72 40 39 := by
  have lo : Wall 121 72 40 := advance (b := 120) (by decide) (by decide) (w120 z).2.1 (by decide) (seed (h := 127) (Small.p2971) (by decide))
  have hi : Wall 121 73 39 := carry (b := 120) (D := 72) (by decide) (by decide) (by decide) (w120 z).2.1
  exact extend (b := 120) (w120 z).2.2 lo hi (by decide)

theorem w122 (z : Premises) : Frame 122 72 44 39 := by
  have lo : Wall 122 72 44 := advance (b := 121) (by decide) (by decide) (w121 z).1 (by decide) (seed (h := 136) (z.1.1.1.1.2.2.1.2.1) (by decide))
  have hi : Wall 122 73 39 := advance (b := 121) (by decide) (by decide) (w121 z).2.1 (by decide) (seed (h := 125) (Profile.pathBad 0 [159] (by decide +kernel)) (by decide))
  exact extend (b := 121) (w121 z).2.2 lo hi (by decide)

theorem w123 (z : Premises) : Frame 123 73 42 38 := by
  have lo : Wall 123 73 42 := advance (b := 122) (by decide) (by decide) (w122 z).2.1 (by decide) (seed (h := 132) (Compact.p18970) (by decide))
  have hi : Wall 123 74 38 := advance (b := 122) (by decide) (by decide) (weaken (E := 74) (w122 z).2.1 (by decide)) (by decide) (seed (h := 123) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 122) (w122 z).2.2 lo hi (by decide)

theorem w124 (z : Premises) : Frame 124 73 49 41 := by
  have lo : Wall 124 73 49 := advance (b := 123) (by decide) (by decide) (w123 z).1 (by decide) (seed (h := 147) (z.1.1.1.1.2.2.1.2.2) (by decide))
  have hi : Wall 124 74 41 := advance (b := 123) (by decide) (by decide) (w123 z).2.1 (by decide) (seed (h := 130) (Small.p3128) (by decide))
  exact extend (b := 123) (w123 z).2.2 lo hi (by decide)

theorem w125 (z : Premises) : Frame 125 74 42 40 := by
  have lo : Wall 125 74 42 := advance (b := 124) (by decide) (by decide) (w124 z).2.1 (by decide) (seed (h := 133) (Compact.p23444) (by decide))
  have hi : Wall 125 75 40 := advance (b := 124) (by decide) (by decide) (weaken (E := 75) (w124 z).2.1 (by decide)) (by decide) (seed (h := 128) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 124) (w124 z).2.2 lo hi (by decide)

theorem w126 (z : Premises) : Frame 126 75 42 40 := by
  have lo : Wall 126 75 42 := advance (b := 125) (by decide) (by decide) (w125 z).2.1 (by decide) (seed (h := 133) (Small.p3214) (by decide))
  have hi : Wall 126 76 40 := carry (b := 125) (D := 75) (by decide) (by decide) (by decide) (w125 z).2.1
  exact extend (b := 125) (w125 z).2.2 lo hi (by decide)

theorem w127 (z : Premises) : Frame 127 75 43 40 := by
  have lo : Wall 127 75 43 := advance (b := 126) (by decide) (by decide) (w126 z).1 (by decide) (seed (h := 136) (z.1.1.1.1.2.2.2.1) (by decide))
  have hi : Wall 127 76 40 := advance (b := 126) (by decide) (by decide) (w126 z).2.1 (by decide) (seed (h := 129) (Profile.pathBad 0 [165] (by decide +kernel)) (by decide))
  exact extend (b := 126) (w126 z).2.2 lo hi (by decide)

theorem w128 (z : Premises) : Frame 128 76 43 39 := by
  have lo : Wall 128 76 43 := advance (b := 127) (by decide) (by decide) (w127 z).2.1 (by decide) (seed (h := 136) (Small.p3468) (by decide))
  have hi : Wall 128 77 39 := advance (b := 127) (by decide) (by decide) (weaken (E := 77) (w127 z).2.1 (by decide)) (by decide) (seed (h := 127) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 127) (w127 z).2.2 lo hi (by decide)

theorem w129 (z : Premises) : Frame 129 76 46 43 := by
  have lo : Wall 129 76 46 := advance (b := 128) (by decide) (by decide) (w128 z).1 (by decide) (seed (h := 143) (z.1.1.1.1.2.2.2.2.1) (by decide))
  have hi : Wall 129 77 43 := advance (b := 128) (by decide) (by decide) (w128 z).2.1 (by decide) (seed (h := 136) (Compact.p24169) (by decide))
  exact extend (b := 128) (w128 z).2.2 lo hi (by decide)

theorem w130 (z : Premises) : Frame 130 77 43 42 := by
  have lo : Wall 130 77 43 := advance (b := 129) (by decide) (by decide) (w129 z).2.1 (by decide) (seed (h := 137) (Compact.p25326) (by decide))
  have hi : Wall 130 78 42 := advance (b := 129) (by decide) (by decide) (weaken (E := 78) (w129 z).2.1 (by decide)) (by decide) (seed (h := 134) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 129) (w129 z).2.2 lo hi (by decide)

theorem w131 (z : Premises) : Frame 131 78 43 42 := by
  have lo : Wall 131 78 43 := carry (b := 130) (D := 77) (by decide) (by decide) (by decide) (w130 z).1
  have hi : Wall 131 79 42 := advance (b := 130) (by decide) (by decide) (weaken (E := 79) (w130 z).2.1 (by decide)) (by decide) (seed (h := 134) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 130) (w130 z).2.2 lo hi (by decide)

theorem w132 (z : Premises) : Frame 132 78 45 41 := by
  have lo : Wall 132 78 45 := advance (b := 131) (by decide) (by decide) (w131 z).1 (by decide) (seed (h := 142) (z.1.1.1.1.2.2.2.2.2) (by decide))
  have hi : Wall 132 79 41 := advance (b := 131) (by decide) (by decide) (w131 z).2.1 (by decide) (seed (h := 133) (Profile.pathBad 0 [171] (by decide +kernel)) (by decide))
  exact extend (b := 131) (w131 z).2.2 lo hi (by decide)

theorem w133 (z : Premises) : Frame 133 79 44 40 := by
  have lo : Wall 133 79 44 := advance (b := 132) (by decide) (by decide) (w132 z).2.1 (by decide) (seed (h := 140) (Compact.p28004) (by decide))
  have hi : Wall 133 80 40 := advance (b := 132) (by decide) (by decide) (weaken (E := 80) (w132 z).2.1 (by decide)) (by decide) (seed (h := 131) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 132) (w132 z).2.2 lo hi (by decide)

theorem w134 (z : Premises) : Frame 134 79 48 41 := by
  have lo : Wall 134 79 48 := advance (b := 133) (by decide) (by decide) (w133 z).1 (by decide) (seed (h := 149) (z.1.1.1.2.1.1.1.1) (by decide))
  have hi : Wall 134 80 41 := advance (b := 133) (by decide) (by decide) (w133 z).2.1 (by decide) (seed (h := 134) (Compact.p28065) (by decide))
  exact extend (b := 133) (w133 z).2.2 lo hi (by decide)

theorem w135 (z : Premises) : Frame 135 80 45 40 := by
  have lo : Wall 135 80 45 := advance (b := 134) (by decide) (by decide) (w134 z).2.1 (by decide) (seed (h := 143) (Compact.p28611) (by decide))
  have hi : Wall 135 81 40 := advance (b := 134) (by decide) (by decide) (weaken (E := 81) (w134 z).2.1 (by decide)) (by decide) (seed (h := 132) (Profile.pathBad 0 [173] (by decide +kernel)) (by decide))
  exact extend (b := 134) (w134 z).2.2 lo hi (by decide)

theorem w136 (z : Premises) : Frame 136 80 51 45 := by
  have lo : Wall 136 80 51 := advance (b := 135) (by decide) (by decide) (w135 z).1 (by decide) (seed (h := 156) (z.1.1.1.2.1.1.1.2) (by decide))
  have hi : Wall 136 81 45 := advance (b := 135) (by decide) (by decide) (w135 z).2.1 (by decide) (seed (h := 143) (Compact.p28878) (by decide))
  exact extend (b := 135) (w135 z).2.2 lo hi (by decide)

theorem w137 (z : Premises) : Frame 137 81 51 44 := by
  have lo : Wall 137 81 51 := carry (b := 136) (D := 80) (by decide) (by decide) (by decide) (w136 z).1
  have hi : Wall 137 82 44 := advance (b := 136) (by decide) (by decide) (weaken (E := 82) (w136 z).2.1 (by decide)) (by decide) (seed (h := 141) (Profile.pathBad 0 [179] (by decide +kernel)) (by decide))
  exact extend (b := 136) (w136 z).2.2 lo hi (by decide)

theorem w138 (z : Premises) : Frame 138 82 46 44 := by
  have lo : Wall 138 82 46 := advance (b := 137) (by decide) (by decide) (w137 z).2.1 (by decide) (seed (h := 146) (Compact.p28886) (by decide))
  have hi : Wall 138 83 44 := carry (b := 137) (D := 82) (by decide) (by decide) (by decide) (w137 z).2.1
  exact extend (b := 137) (w137 z).2.2 lo hi (by decide)

theorem w139 (z : Premises) : Frame 139 82 49 46 := by
  have lo : Wall 139 82 49 := advance (b := 138) (by decide) (by decide) (w138 z).1 (by decide) (seed (h := 153) (z.1.1.1.2.1.1.2.1) (by decide))
  have hi : Wall 139 83 46 := advance (b := 138) (by decide) (by decide) (w138 z).2.1 (by decide) (seed (h := 146) (Compact.p28988) (by decide))
  exact extend (b := 138) (w138 z).2.2 lo hi (by decide)

theorem w140 (z : Premises) : Frame 140 83 47 46 := by
  have lo : Wall 140 83 47 := advance (b := 139) (by decide) (by decide) (w139 z).2.1 (by decide) (seed (h := 149) (Compact.p29929) (by decide))
  have hi : Wall 140 84 46 := carry (b := 139) (D := 83) (by decide) (by decide) (by decide) (w139 z).2.1
  exact extend (b := 139) (w139 z).2.2 lo hi (by decide)

theorem w141 (z : Premises) : Frame 141 83 54 47 := by
  have lo : Wall 141 83 54 := advance (b := 140) (by decide) (by decide) (w140 z).1 (by decide) (seed (h := 164) (z.1.1.1.2.1.1.2.2.1) (by decide))
  have hi : Wall 141 84 47 := advance (b := 140) (by decide) (by decide) (w140 z).2.1 (by decide) (seed (h := 149) (Compact.p30020) (by decide))
  exact extend (b := 140) (w140 z).2.2 lo hi (by decide)

theorem w142 (z : Premises) : Frame 142 84 54 46 := by
  have lo : Wall 142 84 54 := carry (b := 141) (D := 83) (by decide) (by decide) (by decide) (w141 z).1
  have hi : Wall 142 85 46 := advance (b := 141) (by decide) (by decide) (weaken (E := 85) (w141 z).2.1 (by decide)) (by decide) (seed (h := 147) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 141) (w141 z).2.2 lo hi (by decide)

theorem w143 (z : Premises) : Frame 143 85 48 46 := by
  have lo : Wall 143 85 48 := advance (b := 142) (by decide) (by decide) (w142 z).2.1 (by decide) (seed (h := 152) (Compact.p30118) (by decide))
  have hi : Wall 143 86 46 := advance (b := 142) (by decide) (by decide) (weaken (E := 86) (w142 z).2.1 (by decide)) (by decide) (seed (h := 147) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 142) (w142 z).2.2 lo hi (by decide)

theorem w144 (z : Premises) : Frame 144 85 51 46 := by
  have lo : Wall 144 85 51 := advance (b := 143) (by decide) (by decide) (w143 z).1 (by decide) (seed (h := 159) (z.1.1.1.2.1.1.2.2.2) (by decide))
  have hi : Wall 144 86 46 := advance (b := 143) (by decide) (by decide) (w143 z).2.1 (by decide) (seed (h := 148) (Profile.pathBad 0 [188] (by decide +kernel)) (by decide))
  exact extend (b := 143) (w143 z).2.2 lo hi (by decide)

theorem w145 (z : Premises) : Frame 145 86 49 45 := by
  have lo : Wall 145 86 49 := advance (b := 144) (by decide) (by decide) (w144 z).2.1 (by decide) (seed (h := 155) (Compact.p32332) (by decide))
  have hi : Wall 145 87 45 := advance (b := 144) (by decide) (by decide) (weaken (E := 87) (w144 z).2.1 (by decide)) (by decide) (seed (h := 146) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 144) (w144 z).2.2 lo hi (by decide)

theorem w146 (z : Premises) : Frame 146 86 55 49 := by
  have lo : Wall 146 86 55 := advance (b := 145) (by decide) (by decide) (w145 z).1 (by decide) (seed (h := 168) (z.1.1.1.2.1.2.1.1) (by decide))
  have hi : Wall 146 87 49 := advance (b := 145) (by decide) (by decide) (w145 z).2.1 (by decide) (seed (h := 155) (Compact.p32476) (by decide))
  exact extend (b := 145) (w145 z).2.2 lo hi (by decide)

theorem w147 (z : Premises) : Frame 147 87 49 48 := by
  have lo : Wall 147 87 49 := advance (b := 146) (by decide) (by decide) (w146 z).2.1 (by decide) (seed (h := 156) (Compact.p35620) (by decide))
  have hi : Wall 147 88 48 := advance (b := 146) (by decide) (by decide) (weaken (E := 88) (w146 z).2.1 (by decide)) (by decide) (seed (h := 153) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 146) (w146 z).2.2 lo hi (by decide)

theorem w148 (z : Premises) : Frame 148 88 49 48 := by
  have lo : Wall 148 88 49 := advance (b := 147) (by decide) (by decide) (w147 z).2.1 (by decide) (seed (h := 156) (Compact.p35733) (by decide))
  have hi : Wall 148 89 48 := advance (b := 147) (by decide) (by decide) (weaken (E := 89) (w147 z).2.1 (by decide)) (by decide) (seed (h := 153) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 147) (w147 z).2.2 lo hi (by decide)

theorem w149 (z : Premises) : Frame 149 88 50 47 := by
  have lo : Wall 149 88 50 := advance (b := 148) (by decide) (by decide) (w148 z).1 (by decide) (seed (h := 159) (z.1.1.1.2.1.2.1.2.1) (by decide))
  have hi : Wall 149 89 47 := advance (b := 148) (by decide) (by decide) (w148 z).2.1 (by decide) (seed (h := 152) (Profile.pathBad 0 [194] (by decide +kernel)) (by decide))
  exact extend (b := 148) (w148 z).2.2 lo hi (by decide)

theorem w150 (z : Premises) : Frame 150 89 50 46 := by
  have lo : Wall 150 89 50 := advance (b := 149) (by decide) (by decide) (w149 z).2.1 (by decide) (seed (h := 159) (Compact.p36285) (by decide))
  have hi : Wall 150 90 46 := advance (b := 149) (by decide) (by decide) (weaken (E := 90) (w149 z).2.1 (by decide)) (by decide) (seed (h := 150) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 149) (w149 z).2.2 lo hi (by decide)

theorem w151 (z : Premises) : Frame 151 89 52 50 := by
  have lo : Wall 151 89 52 := advance (b := 150) (by decide) (by decide) (w150 z).1 (by decide) (seed (h := 164) (z.1.1.1.2.1.2.1.2.2) (by decide))
  have hi : Wall 151 90 50 := advance (b := 150) (by decide) (by decide) (w150 z).2.1 (by decide) (seed (h := 159) (Compact.p36349) (by decide))
  exact extend (b := 150) (w150 z).2.2 lo hi (by decide)

theorem w152 (z : Premises) : Frame 152 90 51 50 := by
  have lo : Wall 152 90 51 := advance (b := 151) (by decide) (by decide) (w151 z).2.1 (by decide) (seed (h := 162) (Compact.p37259) (by decide))
  have hi : Wall 152 91 50 := carry (b := 151) (D := 90) (by decide) (by decide) (by decide) (w151 z).2.1
  exact extend (b := 151) (w151 z).2.2 lo hi (by decide)

theorem w153 (z : Premises) : Frame 153 90 54 51 := by
  have lo : Wall 153 90 54 := advance (b := 152) (by decide) (by decide) (w152 z).1 (by decide) (seed (h := 169) (z.1.1.1.2.1.2.2.1) (by decide))
  have hi : Wall 153 91 51 := advance (b := 152) (by decide) (by decide) (w152 z).2.1 (by decide) (seed (h := 162) (Compact.p37314) (by decide))
  exact extend (b := 152) (w152 z).2.2 lo hi (by decide)

theorem w154 (z : Premises) : Frame 154 91 54 50 := by
  have lo : Wall 154 91 54 := carry (b := 153) (D := 90) (by decide) (by decide) (by decide) (w153 z).1
  have hi : Wall 154 92 50 := advance (b := 153) (by decide) (by decide) (weaken (E := 92) (w153 z).2.1 (by decide)) (by decide) (seed (h := 160) (Profile.pathBad 0 [202] (by decide +kernel)) (by decide))
  exact extend (b := 153) (w153 z).2.2 lo hi (by decide)

theorem w155 (z : Premises) : Frame 155 92 52 50 := by
  have lo : Wall 155 92 52 := advance (b := 154) (by decide) (by decide) (w154 z).2.1 (by decide) (seed (h := 165) (Compact.p37769) (by decide))
  have hi : Wall 155 93 50 := carry (b := 154) (D := 92) (by decide) (by decide) (by decide) (w154 z).2.1
  exact extend (b := 154) (w154 z).2.2 lo hi (by decide)

theorem w156 (z : Premises) : Frame 156 92 55 52 := by
  have lo : Wall 156 92 55 := advance (b := 155) (by decide) (by decide) (w155 z).1 (by decide) (seed (h := 172) (z.1.1.1.2.1.2.2.2.1) (by decide))
  have hi : Wall 156 93 52 := advance (b := 155) (by decide) (by decide) (w155 z).2.1 (by decide) (seed (h := 165) (Compact.p37893) (by decide))
  exact extend (b := 155) (w155 z).2.2 lo hi (by decide)

theorem w157 (z : Premises) : Frame 157 93 52 52 := by
  have lo : Wall 157 93 52 := advance (b := 156) (by decide) (by decide) (w156 z).2.1 (by decide) (seed (h := 166) (Compact.p39279) (by decide))
  have hi : Wall 157 94 52 := advance (b := 156) (by decide) (by decide) (weaken (E := 94) (w156 z).2.1 (by decide)) (by decide) (seed (h := 166) (Compact.p39279) (by decide))
  exact extend (b := 156) (w156 z).2.2 lo hi (by decide)

theorem w158 (z : Premises) : Frame 158 93 60 52 := by
  have lo : Wall 158 93 60 := advance (b := 157) (by decide) (by decide) (w157 z).1 (by decide) (seed (h := 183) (z.1.1.1.2.1.2.2.2.2) (by decide))
  have hi : Wall 158 94 52 := carry (b := 157) (D := 93) (by decide) (by decide) (by decide) (w157 z).1
  exact extend (b := 157) (w157 z).2.2 lo hi (by decide)

theorem w159 (z : Premises) : Frame 159 94 60 51 := by
  have lo : Wall 159 94 60 := carry (b := 158) (D := 93) (by decide) (by decide) (by decide) (w158 z).1
  have hi : Wall 159 95 51 := advance (b := 158) (by decide) (by decide) (weaken (E := 95) (w158 z).2.1 (by decide)) (by decide) (seed (h := 164) (Profile.pathBad 0 [208] (by decide +kernel)) (by decide))
  exact extend (b := 158) (w158 z).2.2 lo hi (by decide)

theorem w160 (z : Premises) : Frame 160 95 53 51 := by
  have lo : Wall 160 95 53 := advance (b := 159) (by decide) (by decide) (w159 z).2.1 (by decide) (seed (h := 169) (Compact.p39442) (by decide))
  have hi : Wall 160 96 51 := advance (b := 159) (by decide) (by decide) (weaken (E := 96) (w159 z).2.1 (by decide)) (by decide) (seed (h := 164) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 159) (w159 z).2.2 lo hi (by decide)

theorem w161 (z : Premises) : Frame 161 95 57 52 := by
  have lo : Wall 161 95 57 := advance (b := 160) (by decide) (by decide) (w160 z).1 (by decide) (seed (h := 178) (z.1.1.1.2.2.1.1.1) (by decide))
  have hi : Wall 161 96 52 := advance (b := 160) (by decide) (by decide) (w160 z).2.1 (by decide) (seed (h := 167) (Profile.pathBad 0 [211] (by decide +kernel)) (by decide))
  exact extend (b := 160) (w160 z).2.2 lo hi (by decide)

theorem w162 (z : Premises) : Frame 162 96 55 51 := by
  have lo : Wall 162 96 55 := advance (b := 161) (by decide) (by decide) (w161 z).2.1 (by decide) (seed (h := 174) (Compact.p40340) (by decide))
  have hi : Wall 162 97 51 := advance (b := 161) (by decide) (by decide) (weaken (E := 97) (w161 z).2.1 (by decide)) (by decide) (seed (h := 165) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 161) (w161 z).2.2 lo hi (by decide)

theorem w163 (z : Premises) : Frame 163 96 62 54 := by
  have lo : Wall 163 96 62 := advance (b := 162) (by decide) (by decide) (w162 z).1 (by decide) (seed (h := 189) (z.1.1.1.2.2.1.1.2) (by decide))
  have hi : Wall 163 97 54 := advance (b := 162) (by decide) (by decide) (w162 z).2.1 (by decide) (seed (h := 172) (Compact.p40403) (by decide))
  exact extend (b := 162) (w162 z).2.2 lo hi (by decide)

theorem w164 (z : Premises) : Frame 164 97 62 53 := by
  have lo : Wall 164 97 62 := carry (b := 163) (D := 96) (by decide) (by decide) (by decide) (w163 z).1
  have hi : Wall 164 98 53 := advance (b := 163) (by decide) (by decide) (weaken (E := 98) (w163 z).2.1 (by decide)) (by decide) (seed (h := 170) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 163) (w163 z).2.2 lo hi (by decide)

theorem w165 (z : Premises) : Frame 165 98 55 53 := by
  have lo : Wall 165 98 55 := advance (b := 164) (by decide) (by decide) (w164 z).2.1 (by decide) (seed (h := 175) (Compact.p40589) (by decide))
  have hi : Wall 165 99 53 := carry (b := 164) (D := 98) (by decide) (by decide) (by decide) (w164 z).2.1
  exact extend (b := 164) (w164 z).2.2 lo hi (by decide)

theorem w166 (z : Premises) : Frame 166 98 56 53 := by
  have lo : Wall 166 98 56 := advance (b := 165) (by decide) (by decide) (w165 z).1 (by decide) (seed (h := 178) (z.1.1.1.2.2.1.2.1) (by decide))
  have hi : Wall 166 99 53 := advance (b := 165) (by decide) (by decide) (w165 z).2.1 (by decide) (seed (h := 171) (Profile.pathBad 0 [217] (by decide +kernel)) (by decide))
  exact extend (b := 165) (w165 z).2.2 lo hi (by decide)

theorem w167 (z : Premises) : Frame 167 99 56 52 := by
  have lo : Wall 167 99 56 := advance (b := 166) (by decide) (by decide) (w166 z).2.1 (by decide) (seed (h := 178) (Compact.p42203) (by decide))
  have hi : Wall 167 100 52 := advance (b := 166) (by decide) (by decide) (weaken (E := 100) (w166 z).2.1 (by decide)) (by decide) (seed (h := 169) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 166) (w166 z).2.2 lo hi (by decide)

theorem w168 (z : Premises) : Frame 168 99 58 56 := by
  have lo : Wall 168 99 58 := advance (b := 167) (by decide) (by decide) (w167 z).1 (by decide) (seed (h := 183) (z.1.1.1.2.2.1.2.2.1) (by decide))
  have hi : Wall 168 100 56 := advance (b := 167) (by decide) (by decide) (w167 z).2.1 (by decide) (seed (h := 178) (Compact.p42265) (by decide))
  exact extend (b := 167) (w167 z).2.2 lo hi (by decide)

theorem w169 (z : Premises) : Frame 169 100 56 56 := by
  have lo : Wall 169 100 56 := advance (b := 168) (by decide) (by decide) (w168 z).2.1 (by decide) (seed (h := 179) (Compact.p45151) (by decide))
  have hi : Wall 169 101 56 := advance (b := 168) (by decide) (by decide) (weaken (E := 101) (w168 z).2.1 (by decide)) (by decide) (seed (h := 179) (Compact.p45151) (by decide))
  exact extend (b := 168) (w168 z).2.2 lo hi (by decide)

theorem w170 (z : Premises) : Frame 170 100 60 56 := by
  have lo : Wall 170 100 60 := advance (b := 169) (by decide) (by decide) (w169 z).1 (by decide) (seed (h := 188) (z.1.1.1.2.2.1.2.2.2) (by decide))
  have hi : Wall 170 101 56 := carry (b := 169) (D := 100) (by decide) (by decide) (by decide) (w169 z).1
  exact extend (b := 169) (w169 z).2.2 lo hi (by decide)

theorem w171 (z : Premises) : Frame 171 101 60 55 := by
  have lo : Wall 171 101 60 := carry (b := 170) (D := 100) (by decide) (by decide) (by decide) (w170 z).1
  have hi : Wall 171 102 55 := advance (b := 170) (by decide) (by decide) (weaken (E := 102) (w170 z).2.1 (by decide)) (by decide) (seed (h := 177) (Profile.pathBad 0 [224] (by decide +kernel)) (by decide))
  exact extend (b := 170) (w170 z).2.2 lo hi (by decide)

theorem w172 (z : Premises) : Frame 172 102 57 54 := by
  have lo : Wall 172 102 57 := advance (b := 171) (by decide) (by decide) (w171 z).2.1 (by decide) (seed (h := 182) (Compact.p46536) (by decide))
  have hi : Wall 172 103 54 := advance (b := 171) (by decide) (by decide) (weaken (E := 103) (w171 z).2.1 (by decide)) (by decide) (seed (h := 175) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 171) (w171 z).2.2 lo hi (by decide)

theorem w173 (z : Premises) : Frame 173 102 61 57 := by
  have lo : Wall 173 102 61 := advance (b := 172) (by decide) (by decide) (w172 z).1 (by decide) (seed (h := 191) (z.1.1.1.2.2.2.1.1) (by decide))
  have hi : Wall 173 103 57 := carry (b := 172) (D := 102) (by decide) (by decide) (by decide) (w172 z).1
  exact extend (b := 172) (w172 z).2.2 lo hi (by decide)

theorem w174 (z : Premises) : Frame 174 103 58 57 := by
  have lo : Wall 174 103 58 := advance (b := 173) (by decide) (by decide) (w173 z).2.1 (by decide) (seed (h := 185) (Compact.p47252) (by decide))
  have hi : Wall 174 104 57 := carry (b := 173) (D := 103) (by decide) (by decide) (by decide) (w173 z).2.1
  exact extend (b := 173) (w173 z).2.2 lo hi (by decide)

theorem w175 (z : Premises) : Frame 175 103 64 58 := by
  have lo : Wall 175 103 64 := advance (b := 174) (by decide) (by decide) (w174 z).1 (by decide) (seed (h := 198) (z.1.1.1.2.2.2.1.2.1) (by decide))
  have hi : Wall 175 104 58 := advance (b := 174) (by decide) (by decide) (w174 z).2.1 (by decide) (seed (h := 185) (Compact.p47485) (by decide))
  exact extend (b := 174) (w174 z).2.2 lo hi (by decide)

theorem w176 (z : Premises) : Frame 176 104 64 57 := by
  have lo : Wall 176 104 64 := carry (b := 175) (D := 103) (by decide) (by decide) (by decide) (w175 z).1
  have hi : Wall 176 105 57 := advance (b := 175) (by decide) (by decide) (weaken (E := 105) (w175 z).2.1 (by decide)) (by decide) (seed (h := 183) (Profile.pathBad 0 [231] (by decide +kernel)) (by decide))
  exact extend (b := 175) (w175 z).2.2 lo hi (by decide)

theorem w177 (z : Premises) : Frame 177 105 59 57 := by
  have lo : Wall 177 105 59 := advance (b := 176) (by decide) (by decide) (w176 z).2.1 (by decide) (seed (h := 188) (Compact.p47597) (by decide))
  have hi : Wall 177 106 57 := advance (b := 176) (by decide) (by decide) (weaken (E := 106) (w176 z).2.1 (by decide)) (by decide) (seed (h := 183) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 176) (w176 z).2.2 lo hi (by decide)

theorem w178 (z : Premises) : Frame 178 105 62 58 := by
  have lo : Wall 178 105 62 := advance (b := 177) (by decide) (by decide) (w177 z).1 (by decide) (seed (h := 195) (z.1.1.1.2.2.2.1.2.2) (by decide))
  have hi : Wall 178 106 58 := advance (b := 177) (by decide) (by decide) (w177 z).2.1 (by decide) (seed (h := 186) (Profile.pathBad 0 [234, 232] (by decide +kernel)) (by decide))
  exact extend (b := 177) (w177 z).2.2 lo hi (by decide)

theorem w179 (z : Premises) : Frame 179 106 60 58 := by
  have lo : Wall 179 106 60 := advance (b := 178) (by decide) (by decide) (w178 z).2.1 (by decide) (seed (h := 191) (Compact.p48263) (by decide))
  have hi : Wall 179 107 58 := carry (b := 178) (D := 106) (by decide) (by decide) (by decide) (w178 z).2.1
  exact extend (b := 178) (w178 z).2.2 lo hi (by decide)

theorem w180 (z : Premises) : Frame 180 106 63 60 := by
  have lo : Wall 180 106 63 := advance (b := 179) (by decide) (by decide) (w179 z).1 (by decide) (seed (h := 198) (z.1.1.1.2.2.2.2.1) (by decide))
  have hi : Wall 180 107 60 := advance (b := 179) (by decide) (by decide) (w179 z).2.1 (by decide) (seed (h := 191) (Compact.p48325) (by decide))
  exact extend (b := 179) (w179 z).2.2 lo hi (by decide)

theorem w181 (z : Premises) : Frame 181 107 63 59 := by
  have lo : Wall 181 107 63 := carry (b := 180) (D := 106) (by decide) (by decide) (by decide) (w180 z).1
  have hi : Wall 181 108 59 := advance (b := 180) (by decide) (by decide) (weaken (E := 108) (w180 z).2.1 (by decide)) (by decide) (seed (h := 189) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 180) (w180 z).2.2 lo hi (by decide)

theorem w182 (z : Premises) : Frame 182 108 61 58 := by
  have lo : Wall 182 108 61 := advance (b := 181) (by decide) (by decide) (w181 z).2.1 (by decide) (seed (h := 194) (Compact.p48740) (by decide))
  have hi : Wall 182 109 58 := advance (b := 181) (by decide) (by decide) (weaken (E := 109) (w181 z).2.1 (by decide)) (by decide) (seed (h := 187) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 181) (w181 z).2.2 lo hi (by decide)

theorem w183 (z : Premises) : Frame 183 108 62 59 := by
  have lo : Wall 183 108 62 := advance (b := 182) (by decide) (by decide) (w182 z).1 (by decide) (seed (h := 197) (z.1.1.1.2.2.2.2.2.1) (by decide))
  have hi : Wall 183 109 59 := advance (b := 182) (by decide) (by decide) (w182 z).2.1 (by decide) (seed (h := 190) (Profile.pathBad 0 [240] (by decide +kernel)) (by decide))
  exact extend (b := 182) (w182 z).2.2 lo hi (by decide)

theorem w184 (z : Premises) : Frame 184 109 61 59 := by
  have lo : Wall 184 109 61 := advance (b := 183) (by decide) (by decide) (w183 z).2.1 (by decide) (seed (h := 195) (Compact.p49615) (by decide))
  have hi : Wall 184 110 59 := carry (b := 183) (D := 109) (by decide) (by decide) (by decide) (w183 z).2.1
  exact extend (b := 183) (w183 z).2.2 lo hi (by decide)

theorem w185 (z : Premises) : Frame 185 109 64 61 := by
  have lo : Wall 185 109 64 := advance (b := 184) (by decide) (by decide) (w184 z).1 (by decide) (seed (h := 202) (z.1.1.1.2.2.2.2.2.2) (by decide))
  have hi : Wall 185 110 61 := carry (b := 184) (D := 109) (by decide) (by decide) (by decide) (w184 z).1
  exact extend (b := 184) (w184 z).2.2 lo hi (by decide)

theorem w186 (z : Premises) : Frame 186 110 64 61 := by
  have lo : Wall 186 110 64 := carry (b := 185) (D := 109) (by decide) (by decide) (by decide) (w185 z).1
  have hi : Wall 186 111 61 := advance (b := 185) (by decide) (by decide) (weaken (E := 111) (w185 z).2.1 (by decide)) (by decide) (seed (h := 195) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 185) (w185 z).2.2 lo hi (by decide)

theorem w187 (z : Premises) : Frame 187 110 66 62 := by
  have lo : Wall 187 110 66 := advance (b := 186) (by decide) (by decide) (w186 z).1 (by decide) (seed (h := 207) (z.1.1.2.1.1.1.1.1) (by decide))
  have hi : Wall 187 111 62 := advance (b := 186) (by decide) (by decide) (w186 z).2.1 (by decide) (seed (h := 198) (Compact.p50836) (by decide))
  exact extend (b := 186) (w186 z).2.2 lo hi (by decide)

theorem w188 (z : Premises) : Frame 188 111 66 61 := by
  have lo : Wall 188 111 66 := carry (b := 187) (D := 110) (by decide) (by decide) (by decide) (w187 z).1
  have hi : Wall 188 112 61 := advance (b := 187) (by decide) (by decide) (weaken (E := 112) (w187 z).2.1 (by decide)) (by decide) (seed (h := 196) (Profile.pathBad 0 [247] (by decide +kernel)) (by decide))
  exact extend (b := 187) (w187 z).2.2 lo hi (by decide)

theorem w189 (z : Premises) : Frame 189 112 63 61 := by
  have lo : Wall 189 112 63 := advance (b := 188) (by decide) (by decide) (w188 z).2.1 (by decide) (seed (h := 201) (Compact.p51202) (by decide))
  have hi : Wall 189 113 61 := advance (b := 188) (by decide) (by decide) (weaken (E := 113) (w188 z).2.1 (by decide)) (by decide) (seed (h := 196) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 188) (w188 z).2.2 lo hi (by decide)

theorem w190 (z : Premises) : Frame 190 112 66 63 := by
  have lo : Wall 190 112 66 := advance (b := 189) (by decide) (by decide) (w189 z).1 (by decide) (seed (h := 208) (z.1.1.2.1.1.1.1.2) (by decide))
  have hi : Wall 190 113 63 := advance (b := 189) (by decide) (by decide) (w189 z).2.1 (by decide) (seed (h := 201) (Compact.p51286) (by decide))
  exact extend (b := 189) (w189 z).2.2 lo hi (by decide)

theorem w191 (z : Premises) : Frame 191 113 66 63 := by
  have lo : Wall 191 113 66 := carry (b := 190) (D := 112) (by decide) (by decide) (by decide) (w190 z).1
  have hi : Wall 191 114 63 := advance (b := 190) (by decide) (by decide) (weaken (E := 114) (w190 z).2.1 (by decide)) (by decide) (seed (h := 201) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 190) (w190 z).2.2 lo hi (by decide)

theorem w192 (z : Premises) : Frame 192 113 71 64 := by
  have lo : Wall 192 113 71 := advance (b := 191) (by decide) (by decide) (w191 z).1 (by decide) (seed (h := 219) (z.1.1.2.1.1.1.2.1) (by decide))
  have hi : Wall 192 114 64 := advance (b := 191) (by decide) (by decide) (w191 z).2.1 (by decide) (seed (h := 204) (Compact.p51440) (by decide))
  exact extend (b := 191) (w191 z).2.2 lo hi (by decide)

theorem w193 (z : Premises) : Frame 193 114 71 63 := by
  have lo : Wall 193 114 71 := carry (b := 192) (D := 113) (by decide) (by decide) (by decide) (w192 z).1
  have hi : Wall 193 115 63 := advance (b := 192) (by decide) (by decide) (weaken (E := 115) (w192 z).2.1 (by decide)) (by decide) (seed (h := 202) (Profile.pathBad 0 [254] (by decide +kernel)) (by decide))
  exact extend (b := 192) (w192 z).2.2 lo hi (by decide)

theorem w194 (z : Premises) : Frame 194 115 65 62 := by
  have lo : Wall 194 115 65 := advance (b := 193) (by decide) (by decide) (w193 z).2.1 (by decide) (seed (h := 207) (Compact.p51979) (by decide))
  have hi : Wall 194 116 62 := advance (b := 193) (by decide) (by decide) (weaken (E := 116) (w193 z).2.1 (by decide)) (by decide) (seed (h := 200) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 193) (w193 z).2.2 lo hi (by decide)

theorem w195 (z : Premises) : Frame 195 115 68 64 := by
  have lo : Wall 195 115 68 := advance (b := 194) (by decide) (by decide) (w194 z).1 (by decide) (seed (h := 214) (z.1.1.2.1.1.1.2.2.1) (by decide))
  have hi : Wall 195 116 64 := advance (b := 194) (by decide) (by decide) (w194 z).2.1 (by decide) (seed (h := 205) (Profile.pathBad 0 [257, 255] (by decide +kernel)) (by decide))
  exact extend (b := 194) (w194 z).2.2 lo hi (by decide)

theorem w196 (z : Premises) : Frame 196 116 65 64 := by
  have lo : Wall 196 116 65 := advance (b := 195) (by decide) (by decide) (w195 z).2.1 (by decide) (seed (h := 208) (Compact.p52481) (by decide))
  have hi : Wall 196 117 64 := advance (b := 195) (by decide) (by decide) (weaken (E := 117) (w195 z).2.1 (by decide)) (by decide) (seed (h := 205) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 195) (w195 z).2.2 lo hi (by decide)

theorem w197 (z : Premises) : Frame 197 116 70 65 := by
  have lo : Wall 197 116 70 := advance (b := 196) (by decide) (by decide) (w196 z).1 (by decide) (seed (h := 219) (z.1.1.2.1.1.1.2.2.2) (by decide))
  have hi : Wall 197 117 65 := carry (b := 196) (D := 116) (by decide) (by decide) (by decide) (w196 z).1
  exact extend (b := 196) (w196 z).2.2 lo hi (by decide)

theorem w198 (z : Premises) : Frame 198 117 70 64 := by
  have lo : Wall 198 117 70 := carry (b := 197) (D := 116) (by decide) (by decide) (by decide) (w197 z).1
  have hi : Wall 198 118 64 := advance (b := 197) (by decide) (by decide) (weaken (E := 118) (w197 z).2.1 (by decide)) (by decide) (seed (h := 206) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 197) (w197 z).2.2 lo hi (by decide)

theorem w199 (z : Premises) : Frame 199 118 66 64 := by
  have lo : Wall 199 118 66 := advance (b := 198) (by decide) (by decide) (w198 z).2.1 (by decide) (seed (h := 211) (Compact.p52745) (by decide))
  have hi : Wall 199 119 64 := carry (b := 198) (D := 118) (by decide) (by decide) (by decide) (w198 z).2.1
  exact extend (b := 198) (w198 z).2.2 lo hi (by decide)

theorem w200 (z : Premises) : Frame 200 118 68 64 := by
  have lo : Wall 200 118 68 := advance (b := 199) (by decide) (by decide) (w199 z).1 (by decide) (seed (h := 216) (z.1.1.2.1.1.2.1.1) (by decide))
  have hi : Wall 200 119 64 := advance (b := 199) (by decide) (by decide) (w199 z).2.1 (by decide) (seed (h := 207) (Profile.pathBad 0 [262] (by decide +kernel)) (by decide))
  exact extend (b := 199) (w199 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
