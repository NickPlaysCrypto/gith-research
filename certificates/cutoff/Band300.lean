import Band200
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w201 (z : Premises) : Frame 201 119 67 63 := by
  have lo : Wall 201 119 67 := advance (b := 200) (by decide) (by decide) (w200 z).2.1 (by decide) (seed (h := 214) (Compact.p53666) (by decide))
  have hi : Wall 201 120 63 := advance (b := 200) (by decide) (by decide) (weaken (E := 120) (w200 z).2.1 (by decide)) (by decide) (seed (h := 205) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 200) (w200 z).2.2 lo hi (by decide)

theorem w202 (z : Premises) : Frame 202 119 70 67 := by
  have lo : Wall 202 119 70 := advance (b := 201) (by decide) (by decide) (w201 z).1 (by decide) (seed (h := 221) (z.1.1.2.1.1.2.1.2.1) (by decide))
  have hi : Wall 202 120 67 := advance (b := 201) (by decide) (by decide) (w201 z).2.1 (by decide) (seed (h := 214) (Compact.p53770) (by decide))
  exact extend (b := 201) (w201 z).2.2 lo hi (by decide)

theorem w203 (z : Premises) : Frame 203 120 70 67 := by
  have lo : Wall 203 120 70 := carry (b := 202) (D := 119) (by decide) (by decide) (by decide) (w202 z).1
  have hi : Wall 203 121 67 := advance (b := 202) (by decide) (by decide) (weaken (E := 121) (w202 z).2.1 (by decide)) (by decide) (seed (h := 214) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 202) (w202 z).2.2 lo hi (by decide)

theorem w204 (z : Premises) : Frame 204 120 72 68 := by
  have lo : Wall 204 120 72 := advance (b := 203) (by decide) (by decide) (w203 z).1 (by decide) (seed (h := 226) (z.1.1.2.1.1.2.1.2.2) (by decide))
  have hi : Wall 204 121 68 := advance (b := 203) (by decide) (by decide) (w203 z).2.1 (by decide) (seed (h := 217) (Compact.p53883) (by decide))
  exact extend (b := 203) (w203 z).2.2 lo hi (by decide)

theorem w205 (z : Premises) : Frame 205 121 72 67 := by
  have lo : Wall 205 121 72 := carry (b := 204) (D := 120) (by decide) (by decide) (by decide) (w204 z).1
  have hi : Wall 205 122 67 := advance (b := 204) (by decide) (by decide) (weaken (E := 122) (w204 z).2.1 (by decide)) (by decide) (seed (h := 215) (Profile.pathBad 0 [270] (by decide +kernel)) (by decide))
  exact extend (b := 204) (w204 z).2.2 lo hi (by decide)

theorem w206 (z : Premises) : Frame 206 122 69 66 := by
  have lo : Wall 206 122 69 := advance (b := 205) (by decide) (by decide) (w205 z).2.1 (by decide) (seed (h := 220) (Compact.p54468) (by decide))
  have hi : Wall 206 123 66 := advance (b := 205) (by decide) (by decide) (weaken (E := 123) (w205 z).2.1 (by decide)) (by decide) (seed (h := 213) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 205) (w205 z).2.2 lo hi (by decide)

theorem w207 (z : Premises) : Frame 207 122 72 69 := by
  have lo : Wall 207 122 72 := advance (b := 206) (by decide) (by decide) (w206 z).1 (by decide) (seed (h := 227) (z.1.1.2.1.1.2.2.1) (by decide))
  have hi : Wall 207 123 69 := advance (b := 206) (by decide) (by decide) (w206 z).2.1 (by decide) (seed (h := 220) (Compact.p54566) (by decide))
  exact extend (b := 206) (w206 z).2.2 lo hi (by decide)

theorem w208 (z : Premises) : Frame 208 123 72 68 := by
  have lo : Wall 208 123 72 := carry (b := 207) (D := 122) (by decide) (by decide) (by decide) (w207 z).1
  have hi : Wall 208 124 68 := advance (b := 207) (by decide) (by decide) (weaken (E := 124) (w207 z).2.1 (by decide)) (by decide) (seed (h := 218) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 207) (w207 z).2.2 lo hi (by decide)

theorem w209 (z : Premises) : Frame 209 123 75 70 := by
  have lo : Wall 209 123 75 := advance (b := 208) (by decide) (by decide) (w208 z).1 (by decide) (seed (h := 234) (z.1.1.2.1.1.2.2.2.1) (by decide))
  have hi : Wall 209 124 70 := advance (b := 208) (by decide) (by decide) (w208 z).2.1 (by decide) (seed (h := 223) (Compact.p54736) (by decide))
  exact extend (b := 208) (w208 z).2.2 lo hi (by decide)

theorem w210 (z : Premises) : Frame 210 124 75 69 := by
  have lo : Wall 210 124 75 := carry (b := 209) (D := 123) (by decide) (by decide) (by decide) (w209 z).1
  have hi : Wall 210 125 69 := advance (b := 209) (by decide) (by decide) (weaken (E := 125) (w209 z).2.1 (by decide)) (by decide) (seed (h := 221) (Profile.pathBad 0 [277] (by decide +kernel)) (by decide))
  exact extend (b := 209) (w209 z).2.2 lo hi (by decide)

theorem w211 (z : Premises) : Frame 211 125 71 68 := by
  have lo : Wall 211 125 71 := advance (b := 210) (by decide) (by decide) (w210 z).2.1 (by decide) (seed (h := 226) (Compact.p55094) (by decide))
  have hi : Wall 211 126 68 := advance (b := 210) (by decide) (by decide) (weaken (E := 126) (w210 z).2.1 (by decide)) (by decide) (seed (h := 219) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 210) (w210 z).2.2 lo hi (by decide)

theorem w212 (z : Premises) : Frame 212 125 74 70 := by
  have lo : Wall 212 125 74 := advance (b := 211) (by decide) (by decide) (w211 z).1 (by decide) (seed (h := 233) (z.1.1.2.1.1.2.2.2.2) (by decide))
  have hi : Wall 212 126 70 := advance (b := 211) (by decide) (by decide) (w211 z).2.1 (by decide) (seed (h := 224) (Profile.pathBad 0 [280, 278] (by decide +kernel)) (by decide))
  exact extend (b := 211) (w211 z).2.2 lo hi (by decide)

theorem w213 (z : Premises) : Frame 213 126 74 70 := by
  have lo : Wall 213 126 74 := carry (b := 212) (D := 125) (by decide) (by decide) (by decide) (w212 z).1
  have hi : Wall 213 127 70 := carry (b := 212) (D := 126) (by decide) (by decide) (by decide) (w212 z).2.1
  exact extend (b := 212) (w212 z).2.2 lo hi (by decide)

theorem w214 (z : Premises) : Frame 214 126 76 71 := by
  have lo : Wall 214 126 76 := advance (b := 213) (by decide) (by decide) (w213 z).1 (by decide) (seed (h := 238) (z.1.1.2.1.2.1.1.1) (by decide))
  have hi : Wall 214 127 71 := advance (b := 213) (by decide) (by decide) (w213 z).2.1 (by decide) (seed (h := 227) (Compact.p55261) (by decide))
  exact extend (b := 213) (w213 z).2.2 lo hi (by decide)

theorem w215 (z : Premises) : Frame 215 127 76 70 := by
  have lo : Wall 215 127 76 := carry (b := 214) (D := 126) (by decide) (by decide) (by decide) (w214 z).1
  have hi : Wall 215 128 70 := advance (b := 214) (by decide) (by decide) (weaken (E := 128) (w214 z).2.1 (by decide)) (by decide) (seed (h := 225) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 214) (w214 z).2.2 lo hi (by decide)

theorem w216 (z : Premises) : Frame 216 128 72 69 := by
  have lo : Wall 216 128 72 := advance (b := 215) (by decide) (by decide) (w215 z).2.1 (by decide) (seed (h := 230) (Compact.p55953) (by decide))
  have hi : Wall 216 129 69 := advance (b := 215) (by decide) (by decide) (weaken (E := 129) (w215 z).2.1 (by decide)) (by decide) (seed (h := 223) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 215) (w215 z).2.2 lo hi (by decide)

theorem w217 (z : Premises) : Frame 217 128 74 70 := by
  have lo : Wall 217 128 74 := advance (b := 216) (by decide) (by decide) (w216 z).1 (by decide) (seed (h := 235) (z.1.1.2.1.2.1.1.2) (by decide))
  have hi : Wall 217 129 70 := advance (b := 216) (by decide) (by decide) (w216 z).2.1 (by decide) (seed (h := 226) (Profile.pathBad 0 [285] (by decide +kernel)) (by decide))
  exact extend (b := 216) (w216 z).2.2 lo hi (by decide)

theorem w218 (z : Premises) : Frame 218 129 73 70 := by
  have lo : Wall 218 129 73 := advance (b := 217) (by decide) (by decide) (w217 z).2.1 (by decide) (seed (h := 233) (Compact.p56854) (by decide))
  have hi : Wall 218 130 70 := carry (b := 217) (D := 129) (by decide) (by decide) (by decide) (w217 z).2.1
  exact extend (b := 217) (w217 z).2.2 lo hi (by decide)

theorem w219 (z : Premises) : Frame 219 129 76 73 := by
  have lo : Wall 219 129 76 := advance (b := 218) (by decide) (by decide) (w218 z).1 (by decide) (seed (h := 240) (z.1.1.2.1.2.1.2.1) (by decide))
  have hi : Wall 219 130 73 := advance (b := 218) (by decide) (by decide) (w218 z).2.1 (by decide) (seed (h := 233) (Compact.p56944) (by decide))
  exact extend (b := 218) (w218 z).2.2 lo hi (by decide)

theorem w220 (z : Premises) : Frame 220 130 76 73 := by
  have lo : Wall 220 130 76 := carry (b := 219) (D := 129) (by decide) (by decide) (by decide) (w219 z).1
  have hi : Wall 220 131 73 := advance (b := 219) (by decide) (by decide) (weaken (E := 131) (w219 z).2.1 (by decide)) (by decide) (seed (h := 233) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 219) (w219 z).2.2 lo hi (by decide)

theorem w221 (z : Premises) : Frame 221 130 78 74 := by
  have lo : Wall 221 130 78 := advance (b := 220) (by decide) (by decide) (w220 z).1 (by decide) (seed (h := 245) (z.1.1.2.1.2.1.2.2.1) (by decide))
  have hi : Wall 221 131 74 := advance (b := 220) (by decide) (by decide) (w220 z).2.1 (by decide) (seed (h := 236) (Compact.p57110) (by decide))
  exact extend (b := 220) (w220 z).2.2 lo hi (by decide)

theorem w222 (z : Premises) : Frame 222 131 78 73 := by
  have lo : Wall 222 131 78 := carry (b := 221) (D := 130) (by decide) (by decide) (by decide) (w221 z).1
  have hi : Wall 222 132 73 := advance (b := 221) (by decide) (by decide) (weaken (E := 132) (w221 z).2.1 (by decide)) (by decide) (seed (h := 234) (Profile.pathBad 0 [293] (by decide +kernel)) (by decide))
  exact extend (b := 221) (w221 z).2.2 lo hi (by decide)

theorem w223 (z : Premises) : Frame 223 132 74 72 := by
  have lo : Wall 223 132 74 := advance (b := 222) (by decide) (by decide) (w222 z).2.1 (by decide) (seed (h := 237) (Compact.p58550) (by decide))
  have hi : Wall 223 133 72 := advance (b := 222) (by decide) (by decide) (weaken (E := 133) (w222 z).2.1 (by decide)) (by decide) (seed (h := 232) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 222) (w222 z).2.2 lo hi (by decide)

theorem w224 (z : Premises) : Frame 224 132 78 74 := by
  have lo : Wall 224 132 78 := advance (b := 223) (by decide) (by decide) (w223 z).1 (by decide) (seed (h := 246) (z.1.1.2.1.2.1.2.2.2) (by decide))
  have hi : Wall 224 133 74 := carry (b := 223) (D := 132) (by decide) (by decide) (by decide) (w223 z).1
  exact extend (b := 223) (w223 z).2.2 lo hi (by decide)

theorem w225 (z : Premises) : Frame 225 133 78 74 := by
  have lo : Wall 225 133 78 := carry (b := 224) (D := 132) (by decide) (by decide) (by decide) (w224 z).1
  have hi : Wall 225 134 74 := advance (b := 224) (by decide) (by decide) (weaken (E := 134) (w224 z).2.1 (by decide)) (by decide) (seed (h := 237) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 224) (w224 z).2.2 lo hi (by decide)

theorem w226 (z : Premises) : Frame 226 133 81 75 := by
  have lo : Wall 226 133 81 := advance (b := 225) (by decide) (by decide) (w225 z).1 (by decide) (seed (h := 253) (z.1.1.2.1.2.2.1.1) (by decide))
  have hi : Wall 226 134 75 := advance (b := 225) (by decide) (by decide) (w225 z).2.1 (by decide) (seed (h := 240) (Compact.p58777) (by decide))
  exact extend (b := 225) (w225 z).2.2 lo hi (by decide)

theorem w227 (z : Premises) : Frame 227 134 81 74 := by
  have lo : Wall 227 134 81 := carry (b := 226) (D := 133) (by decide) (by decide) (by decide) (w226 z).1
  have hi : Wall 227 135 74 := advance (b := 226) (by decide) (by decide) (weaken (E := 135) (w226 z).2.1 (by decide)) (by decide) (seed (h := 238) (Profile.pathBad 0 [299] (by decide +kernel)) (by decide))
  exact extend (b := 226) (w226 z).2.2 lo hi (by decide)

theorem w228 (z : Premises) : Frame 228 135 76 74 := by
  have lo : Wall 228 135 76 := advance (b := 227) (by decide) (by decide) (w227 z).2.1 (by decide) (seed (h := 243) (Compact.p59000) (by decide))
  have hi : Wall 228 136 74 := advance (b := 227) (by decide) (by decide) (weaken (E := 136) (w227 z).2.1 (by decide)) (by decide) (seed (h := 238) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 227) (w227 z).2.2 lo hi (by decide)

theorem w229 (z : Premises) : Frame 229 135 79 76 := by
  have lo : Wall 229 135 79 := advance (b := 228) (by decide) (by decide) (w228 z).1 (by decide) (seed (h := 250) (z.1.1.2.1.2.2.1.2.1) (by decide))
  have hi : Wall 229 136 76 := advance (b := 228) (by decide) (by decide) (w228 z).2.1 (by decide) (seed (h := 243) (Compact.p59121) (by decide))
  exact extend (b := 228) (w228 z).2.2 lo hi (by decide)

theorem w230 (z : Premises) : Frame 230 136 79 76 := by
  have lo : Wall 230 136 79 := carry (b := 229) (D := 135) (by decide) (by decide) (by decide) (w229 z).1
  have hi : Wall 230 137 76 := advance (b := 229) (by decide) (by decide) (weaken (E := 137) (w229 z).2.1 (by decide)) (by decide) (seed (h := 243) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 229) (w229 z).2.2 lo hi (by decide)

theorem w231 (z : Premises) : Frame 231 136 81 77 := by
  have lo : Wall 231 136 81 := advance (b := 230) (by decide) (by decide) (w230 z).1 (by decide) (seed (h := 255) (z.1.1.2.1.2.2.1.2.2) (by decide))
  have hi : Wall 231 137 77 := advance (b := 230) (by decide) (by decide) (w230 z).2.1 (by decide) (seed (h := 246) (Compact.p59138) (by decide))
  exact extend (b := 230) (w230 z).2.2 lo hi (by decide)

theorem w232 (z : Premises) : Frame 232 137 81 76 := by
  have lo : Wall 232 137 81 := carry (b := 231) (D := 136) (by decide) (by decide) (by decide) (w231 z).1
  have hi : Wall 232 138 76 := advance (b := 231) (by decide) (by decide) (weaken (E := 138) (w231 z).2.1 (by decide)) (by decide) (seed (h := 244) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 231) (w231 z).2.2 lo hi (by decide)

theorem w233 (z : Premises) : Frame 233 138 78 75 := by
  have lo : Wall 233 138 78 := advance (b := 232) (by decide) (by decide) (w232 z).2.1 (by decide) (seed (h := 249) (Compact.p59633) (by decide))
  have hi : Wall 233 139 75 := advance (b := 232) (by decide) (by decide) (weaken (E := 139) (w232 z).2.1 (by decide)) (by decide) (seed (h := 242) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 232) (w232 z).2.2 lo hi (by decide)

theorem w234 (z : Premises) : Frame 234 138 79 76 := by
  have lo : Wall 234 138 79 := advance (b := 233) (by decide) (by decide) (w233 z).1 (by decide) (seed (h := 252) (z.1.1.2.1.2.2.2.1) (by decide))
  have hi : Wall 234 139 76 := advance (b := 233) (by decide) (by decide) (w233 z).2.1 (by decide) (seed (h := 245) (Profile.pathBad 0 [308] (by decide +kernel)) (by decide))
  exact extend (b := 233) (w233 z).2.2 lo hi (by decide)

theorem w235 (z : Premises) : Frame 235 139 79 76 := by
  have lo : Wall 235 139 79 := carry (b := 234) (D := 138) (by decide) (by decide) (by decide) (w234 z).1
  have hi : Wall 235 140 76 := advance (b := 234) (by decide) (by decide) (weaken (E := 140) (w234 z).2.1 (by decide)) (by decide) (seed (h := 245) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 234) (w234 z).2.2 lo hi (by decide)

theorem w236 (z : Premises) : Frame 236 139 81 79 := by
  have lo : Wall 236 139 81 := advance (b := 235) (by decide) (by decide) (w235 z).1 (by decide) (seed (h := 257) (z.1.1.2.1.2.2.2.2.1) (by decide))
  have hi : Wall 236 140 79 := advance (b := 235) (by decide) (by decide) (w235 z).2.1 (by decide) (seed (h := 252) (Compact.p60767) (by decide))
  exact extend (b := 235) (w235 z).2.2 lo hi (by decide)

theorem w237 (z : Premises) : Frame 237 140 81 78 := by
  have lo : Wall 237 140 81 := carry (b := 236) (D := 139) (by decide) (by decide) (by decide) (w236 z).1
  have hi : Wall 237 141 78 := advance (b := 236) (by decide) (by decide) (weaken (E := 141) (w236 z).2.1 (by decide)) (by decide) (seed (h := 250) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 236) (w236 z).2.2 lo hi (by decide)

theorem w238 (z : Premises) : Frame 238 140 83 79 := by
  have lo : Wall 238 140 83 := advance (b := 237) (by decide) (by decide) (w237 z).1 (by decide) (seed (h := 262) (z.1.1.2.1.2.2.2.2.2) (by decide))
  have hi : Wall 238 141 79 := advance (b := 237) (by decide) (by decide) (w237 z).2.1 (by decide) (seed (h := 253) (Compact.p60923) (by decide))
  exact extend (b := 237) (w237 z).2.2 lo hi (by decide)

theorem w239 (z : Premises) : Frame 239 141 83 78 := by
  have lo : Wall 239 141 83 := carry (b := 238) (D := 140) (by decide) (by decide) (by decide) (w238 z).1
  have hi : Wall 239 142 78 := advance (b := 238) (by decide) (by decide) (weaken (E := 142) (w238 z).2.1 (by decide)) (by decide) (seed (h := 251) (Profile.pathBad 0 [315] (by decide +kernel)) (by decide))
  exact extend (b := 238) (w238 z).2.2 lo hi (by decide)

theorem w240 (z : Premises) : Frame 240 142 83 78 := by
  have lo : Wall 240 142 83 := carry (b := 239) (D := 141) (by decide) (by decide) (by decide) (w239 z).1
  have hi : Wall 240 143 78 := advance (b := 239) (by decide) (by decide) (weaken (E := 143) (w239 z).2.1 (by decide)) (by decide) (seed (h := 251) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 239) (w239 z).2.2 lo hi (by decide)

theorem w241 (z : Premises) : Frame 241 142 84 80 := by
  have lo : Wall 241 142 84 := advance (b := 240) (by decide) (by decide) (w240 z).1 (by decide) (seed (h := 265) (z.1.1.2.2.1.1.1.1) (by decide))
  have hi : Wall 241 143 80 := advance (b := 240) (by decide) (by decide) (w240 z).2.1 (by decide) (seed (h := 256) (Compact.p61073) (by decide))
  exact extend (b := 240) (w240 z).2.2 lo hi (by decide)

theorem w242 (z : Premises) : Frame 242 143 84 80 := by
  have lo : Wall 242 143 84 := carry (b := 241) (D := 142) (by decide) (by decide) (by decide) (w241 z).1
  have hi : Wall 242 144 80 := carry (b := 241) (D := 143) (by decide) (by decide) (by decide) (w241 z).2.1
  exact extend (b := 241) (w241 z).2.2 lo hi (by decide)

theorem w243 (z : Premises) : Frame 243 143 87 81 := by
  have lo : Wall 243 143 87 := advance (b := 242) (by decide) (by decide) (w242 z).1 (by decide) (seed (h := 272) (z.1.1.2.2.1.1.1.2) (by decide))
  have hi : Wall 243 144 81 := advance (b := 242) (by decide) (by decide) (w242 z).2.1 (by decide) (seed (h := 259) (Compact.p61260) (by decide))
  exact extend (b := 242) (w242 z).2.2 lo hi (by decide)

theorem w244 (z : Premises) : Frame 244 144 87 80 := by
  have lo : Wall 244 144 87 := carry (b := 243) (D := 143) (by decide) (by decide) (by decide) (w243 z).1
  have hi : Wall 244 145 80 := advance (b := 243) (by decide) (by decide) (weaken (E := 145) (w243 z).2.1 (by decide)) (by decide) (seed (h := 257) (Profile.pathBad 0 [322] (by decide +kernel)) (by decide))
  exact extend (b := 243) (w243 z).2.2 lo hi (by decide)

theorem w245 (z : Premises) : Frame 245 145 82 80 := by
  have lo : Wall 245 145 82 := advance (b := 244) (by decide) (by decide) (w244 z).2.1 (by decide) (seed (h := 262) (Compact.p62209) (by decide))
  have hi : Wall 245 146 80 := advance (b := 244) (by decide) (by decide) (weaken (E := 146) (w244 z).2.1 (by decide)) (by decide) (seed (h := 257) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 244) (w244 z).2.2 lo hi (by decide)

theorem w246 (z : Premises) : Frame 246 145 84 81 := by
  have lo : Wall 246 145 84 := advance (b := 245) (by decide) (by decide) (w245 z).1 (by decide) (seed (h := 267) (z.1.1.2.2.1.1.2.1) (by decide))
  have hi : Wall 246 146 81 := advance (b := 245) (by decide) (by decide) (w245 z).2.1 (by decide) (seed (h := 260) (Profile.pathBad 0 [325, 323] (by decide +kernel)) (by decide))
  exact extend (b := 245) (w245 z).2.2 lo hi (by decide)

theorem w247 (z : Premises) : Frame 247 146 84 81 := by
  have lo : Wall 247 146 84 := carry (b := 246) (D := 145) (by decide) (by decide) (by decide) (w246 z).1
  have hi : Wall 247 147 81 := carry (b := 246) (D := 146) (by decide) (by decide) (by decide) (w246 z).2.1
  exact extend (b := 246) (w246 z).2.2 lo hi (by decide)

theorem w248 (z : Premises) : Frame 248 146 88 83 := by
  have lo : Wall 248 146 88 := advance (b := 247) (by decide) (by decide) (w247 z).1 (by decide) (seed (h := 276) (z.1.1.2.2.1.1.2.2.1) (by decide))
  have hi : Wall 248 147 83 := advance (b := 247) (by decide) (by decide) (w247 z).2.1 (by decide) (seed (h := 265) (Compact.p62821) (by decide))
  exact extend (b := 247) (w247 z).2.2 lo hi (by decide)

theorem w249 (z : Premises) : Frame 249 147 88 82 := by
  have lo : Wall 249 147 88 := carry (b := 248) (D := 146) (by decide) (by decide) (by decide) (w248 z).1
  have hi : Wall 249 148 82 := advance (b := 248) (by decide) (by decide) (weaken (E := 148) (w248 z).2.1 (by decide)) (by decide) (seed (h := 263) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 248) (w248 z).2.2 lo hi (by decide)

theorem w250 (z : Premises) : Frame 250 148 83 82 := by
  have lo : Wall 250 148 83 := advance (b := 249) (by decide) (by decide) (w249 z).2.1 (by decide) (seed (h := 266) (Compact.p62977) (by decide))
  have hi : Wall 250 149 82 := carry (b := 249) (D := 148) (by decide) (by decide) (by decide) (w249 z).2.1
  exact extend (b := 249) (w249 z).2.2 lo hi (by decide)

theorem w251 (z : Premises) : Frame 251 148 85 81 := by
  have lo : Wall 251 148 85 := advance (b := 250) (by decide) (by decide) (w250 z).1 (by decide) (seed (h := 271) (z.1.1.2.2.1.1.2.2.2) (by decide))
  have hi : Wall 251 149 81 := advance (b := 250) (by decide) (by decide) (w250 z).2.1 (by decide) (seed (h := 262) (Profile.pathBad 0 [330] (by decide +kernel)) (by decide))
  exact extend (b := 250) (w250 z).2.2 lo hi (by decide)

theorem w252 (z : Premises) : Frame 252 149 85 80 := by
  have lo : Wall 252 149 85 := carry (b := 251) (D := 148) (by decide) (by decide) (by decide) (w251 z).1
  have hi : Wall 252 150 80 := advance (b := 251) (by decide) (by decide) (weaken (E := 150) (w251 z).2.1 (by decide)) (by decide) (seed (h := 260) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 251) (w251 z).2.2 lo hi (by decide)

theorem w253 (z : Premises) : Frame 253 149 87 84 := by
  have lo : Wall 253 149 87 := advance (b := 252) (by decide) (by decide) (w252 z).1 (by decide) (seed (h := 276) (z.1.1.2.2.1.2.1.1) (by decide))
  have hi : Wall 253 150 84 := advance (b := 252) (by decide) (by decide) (w252 z).2.1 (by decide) (seed (h := 269) (Compact.p63116) (by decide))
  exact extend (b := 252) (w252 z).2.2 lo hi (by decide)

theorem w254 (z : Premises) : Frame 254 150 87 84 := by
  have lo : Wall 254 150 87 := carry (b := 253) (D := 149) (by decide) (by decide) (by decide) (w253 z).1
  have hi : Wall 254 151 84 := advance (b := 253) (by decide) (by decide) (weaken (E := 151) (w253 z).2.1 (by decide)) (by decide) (seed (h := 269) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 253) (w253 z).2.2 lo hi (by decide)

theorem w255 (z : Premises) : Frame 255 150 89 85 := by
  have lo : Wall 255 150 89 := advance (b := 254) (by decide) (by decide) (w254 z).1 (by decide) (seed (h := 281) (z.1.1.2.2.1.2.1.2.1) (by decide))
  have hi : Wall 255 151 85 := advance (b := 254) (by decide) (by decide) (w254 z).2.1 (by decide) (seed (h := 272) (Compact.p63451) (by decide))
  exact extend (b := 254) (w254 z).2.2 lo hi (by decide)

theorem w256 (z : Premises) : Frame 256 151 89 84 := by
  have lo : Wall 256 151 89 := carry (b := 255) (D := 150) (by decide) (by decide) (by decide) (w255 z).1
  have hi : Wall 256 152 84 := advance (b := 255) (by decide) (by decide) (weaken (E := 152) (w255 z).2.1 (by decide)) (by decide) (seed (h := 270) (Profile.pathBad 0 [338] (by decide +kernel)) (by decide))
  exact extend (b := 255) (w255 z).2.2 lo hi (by decide)

theorem w257 (z : Premises) : Frame 257 152 89 84 := by
  have lo : Wall 257 152 89 := carry (b := 256) (D := 151) (by decide) (by decide) (by decide) (w256 z).1
  have hi : Wall 257 153 84 := advance (b := 256) (by decide) (by decide) (weaken (E := 153) (w256 z).2.1 (by decide)) (by decide) (seed (h := 270) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 256) (w256 z).2.2 lo hi (by decide)

theorem w258 (z : Premises) : Frame 258 152 88 86 := by
  have lo : Wall 258 152 88 := advance (b := 257) (by decide) (by decide) (w257 z).1 (by decide) (seed (h := 280) (z.1.1.2.2.1.2.1.2.2) (by decide))
  have hi : Wall 258 153 86 := advance (b := 257) (by decide) (by decide) (w257 z).2.1 (by decide) (seed (h := 275) (Compact.p63586) (by decide))
  exact extend (b := 257) (w257 z).2.2 lo hi (by decide)

theorem w259 (z : Premises) : Frame 259 153 88 85 := by
  have lo : Wall 259 153 88 := carry (b := 258) (D := 152) (by decide) (by decide) (by decide) (w258 z).1
  have hi : Wall 259 154 85 := advance (b := 258) (by decide) (by decide) (weaken (E := 154) (w258 z).2.1 (by decide)) (by decide) (seed (h := 273) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 258) (w258 z).2.2 lo hi (by decide)

theorem w260 (z : Premises) : Frame 260 153 93 87 := by
  have lo : Wall 260 153 93 := advance (b := 259) (by decide) (by decide) (w259 z).1 (by decide) (seed (h := 291) (z.1.1.2.2.1.2.2.1) (by decide))
  have hi : Wall 260 154 87 := advance (b := 259) (by decide) (by decide) (w259 z).2.1 (by decide) (seed (h := 278) (Compact.p63749) (by decide))
  exact extend (b := 259) (w259 z).2.2 lo hi (by decide)

theorem w261 (z : Premises) : Frame 261 154 93 86 := by
  have lo : Wall 261 154 93 := carry (b := 260) (D := 153) (by decide) (by decide) (by decide) (w260 z).1
  have hi : Wall 261 155 86 := advance (b := 260) (by decide) (by decide) (weaken (E := 155) (w260 z).2.1 (by decide)) (by decide) (seed (h := 276) (Profile.pathBad 0 [345] (by decide +kernel)) (by decide))
  exact extend (b := 260) (w260 z).2.2 lo hi (by decide)

theorem w262 (z : Premises) : Frame 262 155 85 85 := by
  have lo : Wall 262 155 85 := advance (b := 261) (by decide) (by decide) (w261 z).2.1 (by decide) (seed (h := 275) (z.1.1.2.2.1.2.2.2.1) (by decide))
  have hi : Wall 262 156 85 := weaken lo (by decide)
  exact extend (b := 261) (w261 z).2.2 lo hi (by decide)

theorem w263 (z : Premises) : Frame 263 155 90 85 := by
  have lo : Wall 263 155 90 := advance (b := 262) (by decide) (by decide) (w262 z).1 (by decide) (seed (h := 286) (z.1.1.2.2.1.2.2.2.2) (by decide))
  have hi : Wall 263 156 85 := carry (b := 262) (D := 155) (by decide) (by decide) (by decide) (w262 z).1
  exact extend (b := 262) (w262 z).2.2 lo hi (by decide)

theorem w264 (z : Premises) : Frame 264 156 90 84 := by
  have lo : Wall 264 156 90 := carry (b := 263) (D := 155) (by decide) (by decide) (by decide) (w263 z).1
  have hi : Wall 264 157 84 := advance (b := 263) (by decide) (by decide) (weaken (E := 157) (w263 z).2.1 (by decide)) (by decide) (seed (h := 273) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 263) (w263 z).2.2 lo hi (by decide)

theorem w265 (z : Premises) : Frame 265 156 94 88 := by
  have lo : Wall 265 156 94 := advance (b := 264) (by decide) (by decide) (w264 z).1 (by decide) (seed (h := 295) (z.1.1.2.2.2.1.1.1) (by decide))
  have hi : Wall 265 157 88 := advance (b := 264) (by decide) (by decide) (w264 z).2.1 (by decide) (seed (h := 282) (Compact.p63893) (by decide))
  exact extend (b := 264) (w264 z).2.2 lo hi (by decide)

theorem w266 (z : Premises) : Frame 266 157 94 87 := by
  have lo : Wall 266 157 94 := carry (b := 265) (D := 156) (by decide) (by decide) (by decide) (w265 z).1
  have hi : Wall 266 158 87 := advance (b := 265) (by decide) (by decide) (weaken (E := 158) (w265 z).2.1 (by decide)) (by decide) (seed (h := 280) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 265) (w265 z).2.2 lo hi (by decide)

theorem w267 (z : Premises) : Frame 267 158 89 86 := by
  have lo : Wall 267 158 89 := advance (b := 266) (by decide) (by decide) (w266 z).2.1 (by decide) (seed (h := 285) (Compact.p64195) (by decide))
  have hi : Wall 267 159 86 := advance (b := 266) (by decide) (by decide) (weaken (E := 159) (w266 z).2.1 (by decide)) (by decide) (seed (h := 278) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 266) (w266 z).2.2 lo hi (by decide)

theorem w268 (z : Premises) : Frame 268 158 90 86 := by
  have lo : Wall 268 158 90 := advance (b := 267) (by decide) (by decide) (w267 z).1 (by decide) (seed (h := 288) (z.1.1.2.2.2.1.1.2) (by decide))
  have hi : Wall 268 159 86 := advance (b := 267) (by decide) (by decide) (w267 z).2.1 (by decide) (seed (h := 279) (Profile.pathBad 0 [352] (by decide +kernel)) (by decide))
  exact extend (b := 267) (w267 z).2.2 lo hi (by decide)

theorem w269 (z : Premises) : Frame 269 159 90 85 := by
  have lo : Wall 269 159 90 := carry (b := 268) (D := 158) (by decide) (by decide) (by decide) (w268 z).1
  have hi : Wall 269 160 85 := advance (b := 268) (by decide) (by decide) (weaken (E := 160) (w268 z).2.1 (by decide)) (by decide) (seed (h := 277) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 268) (w268 z).2.2 lo hi (by decide)

theorem w270 (z : Premises) : Frame 270 159 92 90 := by
  have lo : Wall 270 159 92 := advance (b := 269) (by decide) (by decide) (w269 z).1 (by decide) (seed (h := 293) (z.1.1.2.2.2.1.2.1) (by decide))
  have hi : Wall 270 160 90 := advance (b := 269) (by decide) (by decide) (w269 z).2.1 (by decide) (seed (h := 288) (Compact.p64353) (by decide))
  exact extend (b := 269) (w269 z).2.2 lo hi (by decide)

theorem w271 (z : Premises) : Frame 271 160 92 89 := by
  have lo : Wall 271 160 92 := carry (b := 270) (D := 159) (by decide) (by decide) (by decide) (w270 z).1
  have hi : Wall 271 161 89 := advance (b := 270) (by decide) (by decide) (weaken (E := 161) (w270 z).2.1 (by decide)) (by decide) (seed (h := 286) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 270) (w270 z).2.2 lo hi (by decide)

theorem w272 (z : Premises) : Frame 272 160 94 91 := by
  have lo : Wall 272 160 94 := advance (b := 271) (by decide) (by decide) (w271 z).1 (by decide) (seed (h := 298) (z.1.1.2.2.2.1.2.2.1) (by decide))
  have hi : Wall 272 161 91 := advance (b := 271) (by decide) (by decide) (w271 z).2.1 (by decide) (seed (h := 291) (Compact.p64657) (by decide))
  exact extend (b := 271) (w271 z).2.2 lo hi (by decide)

theorem w273 (z : Premises) : Frame 273 161 94 90 := by
  have lo : Wall 273 161 94 := carry (b := 272) (D := 160) (by decide) (by decide) (by decide) (w272 z).1
  have hi : Wall 273 162 90 := advance (b := 272) (by decide) (by decide) (weaken (E := 162) (w272 z).2.1 (by decide)) (by decide) (seed (h := 289) (Profile.pathBad 0 [361] (by decide +kernel)) (by decide))
  exact extend (b := 272) (w272 z).2.2 lo hi (by decide)

theorem w274 (z : Premises) : Frame 274 162 94 89 := by
  have lo : Wall 274 162 94 := carry (b := 273) (D := 161) (by decide) (by decide) (by decide) (w273 z).1
  have hi : Wall 274 163 89 := advance (b := 273) (by decide) (by decide) (weaken (E := 163) (w273 z).2.1 (by decide)) (by decide) (seed (h := 287) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 273) (w273 z).2.2 lo hi (by decide)

theorem w275 (z : Premises) : Frame 275 162 95 92 := by
  have lo : Wall 275 162 95 := advance (b := 274) (by decide) (by decide) (w274 z).1 (by decide) (seed (h := 301) (z.1.1.2.2.2.1.2.2.2) (by decide))
  have hi : Wall 275 163 92 := advance (b := 274) (by decide) (by decide) (w274 z).2.1 (by decide) (seed (h := 294) (Compact.p65253) (by decide))
  exact extend (b := 274) (w274 z).2.2 lo hi (by decide)

theorem w276 (z : Premises) : Frame 276 163 95 92 := by
  have lo : Wall 276 163 95 := carry (b := 275) (D := 162) (by decide) (by decide) (by decide) (w275 z).1
  have hi : Wall 276 164 92 := advance (b := 275) (by decide) (by decide) (weaken (E := 164) (w275 z).2.1 (by decide)) (by decide) (seed (h := 294) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 275) (w275 z).2.2 lo hi (by decide)

theorem w277 (z : Premises) : Frame 277 163 100 92 := by
  have lo : Wall 277 163 100 := advance (b := 276) (by decide) (by decide) (w276 z).1 (by decide) (seed (h := 312) (z.1.1.2.2.2.2.1.1) (by decide))
  have hi : Wall 277 164 92 := advance (b := 276) (by decide) (by decide) (w276 z).2.1 (by decide) (seed (h := 295) (Compact.p65506) (by decide))
  exact extend (b := 276) (w276 z).2.2 lo hi (by decide)

theorem w278 (z : Premises) : Frame 278 164 100 91 := by
  have lo : Wall 278 164 100 := carry (b := 277) (D := 163) (by decide) (by decide) (by decide) (w277 z).1
  have hi : Wall 278 165 91 := advance (b := 277) (by decide) (by decide) (weaken (E := 165) (w277 z).2.1 (by decide)) (by decide) (seed (h := 293) (Profile.pathBad 0 [367] (by decide +kernel)) (by decide))
  exact extend (b := 277) (w277 z).2.2 lo hi (by decide)

theorem w279 (z : Premises) : Frame 279 165 90 90 := by
  have lo : Wall 279 165 90 := advance (b := 278) (by decide) (by decide) (w278 z).2.1 (by decide) (seed (h := 292) (z.1.1.2.2.2.2.1.2.1) (by decide))
  have hi : Wall 279 166 90 := weaken lo (by decide)
  exact extend (b := 278) (w278 z).2.2 lo hi (by decide)

theorem w280 (z : Premises) : Frame 280 165 96 90 := by
  have lo : Wall 280 165 96 := advance (b := 279) (by decide) (by decide) (w279 z).1 (by decide) (seed (h := 305) (z.1.1.2.2.2.2.1.2.2) (by decide))
  have hi : Wall 280 166 90 := carry (b := 279) (D := 165) (by decide) (by decide) (by decide) (w279 z).1
  exact extend (b := 279) (w279 z).2.2 lo hi (by decide)

theorem w281 (z : Premises) : Frame 281 166 96 89 := by
  have lo : Wall 281 166 96 := carry (b := 280) (D := 165) (by decide) (by decide) (by decide) (w280 z).1
  have hi : Wall 281 167 89 := advance (b := 280) (by decide) (by decide) (weaken (E := 167) (w280 z).2.1 (by decide)) (by decide) (seed (h := 290) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 280) (w280 z).2.2 lo hi (by decide)

theorem w282 (z : Premises) : Frame 282 166 100 94 := by
  have lo : Wall 282 166 100 := advance (b := 281) (by decide) (by decide) (w281 z).1 (by decide) (seed (h := 314) (z.1.1.2.2.2.2.2.1) (by decide))
  have hi : Wall 282 167 94 := advance (b := 281) (by decide) (by decide) (w281 z).2.1 (by decide) (seed (h := 301) (Compact.p65659) (by decide))
  exact extend (b := 281) (w281 z).2.2 lo hi (by decide)

theorem w283 (z : Premises) : Frame 283 167 94 93 := by
  have lo : Wall 283 167 94 := advance (b := 282) (by decide) (by decide) (w282 z).2.1 (by decide) (seed (h := 302) (z.1.1.2.2.2.2.2.2.1) (by decide))
  have hi : Wall 283 168 93 := advance (b := 282) (by decide) (by decide) (weaken (E := 168) (w282 z).2.1 (by decide)) (by decide) (seed (h := 299) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 282) (w282 z).2.2 lo hi (by decide)

theorem w284 (z : Premises) : Frame 284 168 94 92 := by
  have lo : Wall 284 168 94 := carry (b := 283) (D := 167) (by decide) (by decide) (by decide) (w283 z).1
  have hi : Wall 284 169 92 := advance (b := 283) (by decide) (by decide) (weaken (E := 169) (w283 z).2.1 (by decide)) (by decide) (seed (h := 297) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 283) (w283 z).2.2 lo hi (by decide)

theorem w285 (z : Premises) : Frame 285 168 96 92 := by
  have lo : Wall 285 168 96 := advance (b := 284) (by decide) (by decide) (w284 z).1 (by decide) (seed (h := 307) (z.1.1.2.2.2.2.2.2.2) (by decide))
  have hi : Wall 285 169 92 := advance (b := 284) (by decide) (by decide) (w284 z).2.1 (by decide) (seed (h := 298) (Profile.pathBad 0 [375] (by decide +kernel)) (by decide))
  exact extend (b := 284) (w284 z).2.2 lo hi (by decide)

theorem w286 (z : Premises) : Frame 286 169 96 91 := by
  have lo : Wall 286 169 96 := carry (b := 285) (D := 168) (by decide) (by decide) (by decide) (w285 z).1
  have hi : Wall 286 170 91 := advance (b := 285) (by decide) (by decide) (weaken (E := 170) (w285 z).2.1 (by decide)) (by decide) (seed (h := 296) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 285) (w285 z).2.2 lo hi (by decide)

theorem w287 (z : Premises) : Frame 287 169 97 96 := by
  have lo : Wall 287 169 97 := advance (b := 286) (by decide) (by decide) (w286 z).1 (by decide) (seed (h := 310) (z.1.2.1.1.1.1.1.1) (by decide))
  have hi : Wall 287 170 96 := advance (b := 286) (by decide) (by decide) (w286 z).2.1 (by decide) (seed (h := 307) (Compact.p65814) (by decide))
  exact extend (b := 286) (w286 z).2.2 lo hi (by decide)

theorem w288 (z : Premises) : Frame 288 170 97 95 := by
  have lo : Wall 288 170 97 := carry (b := 287) (D := 169) (by decide) (by decide) (by decide) (w287 z).1
  have hi : Wall 288 171 95 := advance (b := 287) (by decide) (by decide) (weaken (E := 171) (w287 z).2.1 (by decide)) (by decide) (seed (h := 305) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 287) (w287 z).2.2 lo hi (by decide)

theorem w289 (z : Premises) : Frame 289 170 99 97 := by
  have lo : Wall 289 170 99 := advance (b := 288) (by decide) (by decide) (w288 z).1 (by decide) (seed (h := 315) (z.1.2.1.1.1.1.1.2) (by decide))
  have hi : Wall 289 171 97 := carry (b := 288) (D := 170) (by decide) (by decide) (by decide) (w288 z).1
  exact extend (b := 288) (w288 z).2.2 lo hi (by decide)

theorem w290 (z : Premises) : Frame 290 171 99 96 := by
  have lo : Wall 290 171 99 := carry (b := 289) (D := 170) (by decide) (by decide) (by decide) (w289 z).1
  have hi : Wall 290 172 96 := advance (b := 289) (by decide) (by decide) (weaken (E := 172) (w289 z).2.1 (by decide)) (by decide) (seed (h := 308) (Profile.pathBad 0 [384] (by decide +kernel)) (by decide))
  exact extend (b := 289) (w289 z).2.2 lo hi (by decide)

theorem w291 (z : Premises) : Frame 291 172 99 95 := by
  have lo : Wall 291 172 99 := carry (b := 290) (D := 171) (by decide) (by decide) (by decide) (w290 z).1
  have hi : Wall 291 173 95 := advance (b := 290) (by decide) (by decide) (weaken (E := 173) (w290 z).2.1 (by decide)) (by decide) (seed (h := 306) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 290) (w290 z).2.2 lo hi (by decide)

theorem w292 (z : Premises) : Frame 292 172 100 97 := by
  have lo : Wall 292 172 100 := advance (b := 291) (by decide) (by decide) (w291 z).1 (by decide) (seed (h := 318) (z.1.2.1.1.1.1.2.1) (by decide))
  have hi : Wall 292 173 97 := advance (b := 291) (by decide) (by decide) (w291 z).2.1 (by decide) (seed (h := 311) (Compact.p65972) (by decide))
  exact extend (b := 291) (w291 z).2.2 lo hi (by decide)

theorem w293 (z : Premises) : Frame 293 173 100 96 := by
  have lo : Wall 293 173 100 := carry (b := 292) (D := 172) (by decide) (by decide) (by decide) (w292 z).1
  have hi : Wall 293 174 96 := advance (b := 292) (by decide) (by decide) (weaken (E := 174) (w292 z).2.1 (by decide)) (by decide) (seed (h := 309) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 292) (w292 z).2.2 lo hi (by decide)

theorem w294 (z : Premises) : Frame 294 173 102 98 := by
  have lo : Wall 294 173 102 := advance (b := 293) (by decide) (by decide) (w293 z).1 (by decide) (seed (h := 323) (z.1.2.1.1.1.1.2.2.1) (by decide))
  have hi : Wall 294 174 98 := advance (b := 293) (by decide) (by decide) (w293 z).2.1 (by decide) (seed (h := 314) (Compact.p66132) (by decide))
  exact extend (b := 293) (w293 z).2.2 lo hi (by decide)

theorem w295 (z : Premises) : Frame 295 174 102 97 := by
  have lo : Wall 295 174 102 := carry (b := 294) (D := 173) (by decide) (by decide) (by decide) (w294 z).1
  have hi : Wall 295 175 97 := advance (b := 294) (by decide) (by decide) (weaken (E := 175) (w294 z).2.1 (by decide)) (by decide) (seed (h := 312) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 294) (w294 z).2.2 lo hi (by decide)

theorem w296 (z : Premises) : Frame 296 175 102 97 := by
  have lo : Wall 296 175 102 := carry (b := 295) (D := 174) (by decide) (by decide) (by decide) (w295 z).1
  have hi : Wall 296 176 97 := advance (b := 295) (by decide) (by decide) (weaken (E := 176) (w295 z).2.1 (by decide)) (by decide) (seed (h := 312) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 295) (w295 z).2.2 lo hi (by decide)

theorem w297 (z : Premises) : Frame 297 175 102 97 := by
  have lo : Wall 297 175 102 := advance (b := 296) (by decide) (by decide) (w296 z).1 (by decide) (seed (h := 324) (z.1.2.1.1.1.1.2.2.2) (by decide))
  have hi : Wall 297 176 97 := advance (b := 296) (by decide) (by decide) (w296 z).2.1 (by decide) (seed (h := 313) (Profile.pathBad 0 [392] (by decide +kernel)) (by decide))
  exact extend (b := 296) (w296 z).2.2 lo hi (by decide)

theorem w298 (z : Premises) : Frame 298 176 102 96 := by
  have lo : Wall 298 176 102 := carry (b := 297) (D := 175) (by decide) (by decide) (by decide) (w297 z).1
  have hi : Wall 298 177 96 := advance (b := 297) (by decide) (by decide) (weaken (E := 177) (w297 z).2.1 (by decide)) (by decide) (seed (h := 311) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 297) (w297 z).2.2 lo hi (by decide)

theorem w299 (z : Premises) : Frame 299 176 106 100 := by
  have lo : Wall 299 176 106 := advance (b := 298) (by decide) (by decide) (w298 z).1 (by decide) (seed (h := 333) (z.1.2.1.1.1.2.1.1) (by decide))
  have hi : Wall 299 177 100 := advance (b := 298) (by decide) (by decide) (w298 z).2.1 (by decide) (seed (h := 320) (Compact.p66293) (by decide))
  exact extend (b := 298) (w298 z).2.2 lo hi (by decide)

theorem w300 (z : Premises) : Frame 300 177 99 99 := by
  have lo : Wall 300 177 99 := advance (b := 299) (by decide) (by decide) (w299 z).2.1 (by decide) (seed (h := 319) (z.1.2.1.1.1.2.1.2) (by decide))
  have hi : Wall 300 178 99 := weaken lo (by decide)
  exact extend (b := 299) (w299 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
