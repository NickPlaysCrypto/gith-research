import Band300
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w301 (z : Premises) : Frame 301 178 99 99 := by
  have lo : Wall 301 178 99 := carry (b := 300) (D := 177) (by decide) (by decide) (by decide) (w300 z).1
  have hi : Wall 301 179 99 := advance (b := 300) (by decide) (by decide) (weaken (E := 179) (w300 z).2.1 (by decide)) (by decide) (seed (h := 318) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 300) (w300 z).2.2 lo hi (by decide)

theorem w302 (z : Premises) : Frame 302 178 101 98 := by
  have lo : Wall 302 178 101 := advance (b := 301) (by decide) (by decide) (w301 z).1 (by decide) (seed (h := 324) (z.1.2.1.1.1.2.2.1) (by decide))
  have hi : Wall 302 179 98 := advance (b := 301) (by decide) (by decide) (w301 z).2.1 (by decide) (seed (h := 317) (Profile.pathBad 0 [398] (by decide +kernel)) (by decide))
  exact extend (b := 301) (w301 z).2.2 lo hi (by decide)

theorem w303 (z : Premises) : Frame 303 179 101 98 := by
  have lo : Wall 303 179 101 := carry (b := 302) (D := 178) (by decide) (by decide) (by decide) (w302 z).1
  have hi : Wall 303 180 98 := carry (b := 302) (D := 179) (by decide) (by decide) (by decide) (w302 z).2.1
  exact extend (b := 302) (w302 z).2.2 lo hi (by decide)

theorem w304 (z : Premises) : Frame 304 179 102 101 := by
  have lo : Wall 304 179 102 := advance (b := 303) (by decide) (by decide) (w303 z).1 (by decide) (seed (h := 327) (z.1.2.1.1.1.2.2.2.1) (by decide))
  have hi : Wall 304 180 101 := advance (b := 303) (by decide) (by decide) (w303 z).2.1 (by decide) (seed (h := 324) (Compact.p66457) (by decide))
  exact extend (b := 303) (w303 z).2.2 lo hi (by decide)

theorem w305 (z : Premises) : Frame 305 180 102 100 := by
  have lo : Wall 305 180 102 := carry (b := 304) (D := 179) (by decide) (by decide) (by decide) (w304 z).1
  have hi : Wall 305 181 100 := advance (b := 304) (by decide) (by decide) (weaken (E := 181) (w304 z).2.1 (by decide)) (by decide) (seed (h := 322) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 304) (w304 z).2.2 lo hi (by decide)

theorem w306 (z : Premises) : Frame 306 180 105 102 := by
  have lo : Wall 306 180 105 := advance (b := 305) (by decide) (by decide) (w305 z).1 (by decide) (seed (h := 334) (z.1.2.1.1.1.2.2.2.2) (by decide))
  have hi : Wall 306 181 102 := carry (b := 305) (D := 180) (by decide) (by decide) (by decide) (w305 z).1
  exact extend (b := 305) (w305 z).2.2 lo hi (by decide)

theorem w307 (z : Premises) : Frame 307 181 105 101 := by
  have lo : Wall 307 181 105 := carry (b := 306) (D := 180) (by decide) (by decide) (by decide) (w306 z).1
  have hi : Wall 307 182 101 := advance (b := 306) (by decide) (by decide) (weaken (E := 182) (w306 z).2.1 (by decide)) (by decide) (seed (h := 325) (Profile.pathBad 0 [406] (by decide +kernel)) (by decide))
  exact extend (b := 306) (w306 z).2.2 lo hi (by decide)

theorem w308 (z : Premises) : Frame 308 182 105 100 := by
  have lo : Wall 308 182 105 := carry (b := 307) (D := 181) (by decide) (by decide) (by decide) (w307 z).1
  have hi : Wall 308 183 100 := advance (b := 307) (by decide) (by decide) (weaken (E := 183) (w307 z).2.1 (by decide)) (by decide) (seed (h := 323) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 307) (w307 z).2.2 lo hi (by decide)

theorem w309 (z : Premises) : Frame 309 182 106 103 := by
  have lo : Wall 309 182 106 := advance (b := 308) (by decide) (by decide) (w308 z).1 (by decide) (seed (h := 337) (z.1.2.1.1.2.1.1.1) (by decide))
  have hi : Wall 309 183 103 := advance (b := 308) (by decide) (by decide) (w308 z).2.1 (by decide) (seed (h := 330) (Compact.p66624) (by decide))
  exact extend (b := 308) (w308 z).2.2 lo hi (by decide)

theorem w310 (z : Premises) : Frame 310 183 106 103 := by
  have lo : Wall 310 183 106 := carry (b := 309) (D := 182) (by decide) (by decide) (by decide) (w309 z).1
  have hi : Wall 310 184 103 := advance (b := 309) (by decide) (by decide) (weaken (E := 184) (w309 z).2.1 (by decide)) (by decide) (seed (h := 330) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 309) (w309 z).2.2 lo hi (by decide)

theorem w311 (z : Premises) : Frame 311 183 108 106 := by
  have lo : Wall 311 183 108 := advance (b := 310) (by decide) (by decide) (w310 z).1 (by decide) (seed (h := 342) (z.1.2.1.1.2.1.1.2) (by decide))
  have hi : Wall 311 184 106 := carry (b := 310) (D := 183) (by decide) (by decide) (by decide) (w310 z).1
  exact extend (b := 310) (w310 z).2.2 lo hi (by decide)

theorem w312 (z : Premises) : Frame 312 184 108 106 := by
  have lo : Wall 312 184 108 := carry (b := 311) (D := 183) (by decide) (by decide) (by decide) (w311 z).1
  have hi : Wall 312 185 106 := advance (b := 311) (by decide) (by decide) (weaken (E := 185) (w311 z).2.1 (by decide)) (by decide) (seed (h := 337) (Profile.pathBad 0 [416] (by decide +kernel)) (by decide))
  exact extend (b := 311) (w311 z).2.2 lo hi (by decide)

theorem w313 (z : Premises) : Frame 313 185 108 105 := by
  have lo : Wall 313 185 108 := carry (b := 312) (D := 184) (by decide) (by decide) (by decide) (w312 z).1
  have hi : Wall 313 186 105 := advance (b := 312) (by decide) (by decide) (weaken (E := 186) (w312 z).2.1 (by decide)) (by decide) (seed (h := 335) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 312) (w312 z).2.2 lo hi (by decide)

theorem w314 (z : Premises) : Frame 314 185 107 104 := by
  have lo : Wall 314 185 107 := advance (b := 313) (by decide) (by decide) (w313 z).1 (by decide) (seed (h := 341) (z.1.2.1.1.2.1.2.1) (by decide))
  have hi : Wall 314 186 104 := advance (b := 313) (by decide) (by decide) (w313 z).2.1 (by decide) (seed (h := 334) (Profile.pathBad 0 [416] (by decide +kernel)) (by decide))
  exact extend (b := 313) (w313 z).2.2 lo hi (by decide)

theorem w315 (z : Premises) : Frame 315 186 107 104 := by
  have lo : Wall 315 186 107 := carry (b := 314) (D := 185) (by decide) (by decide) (by decide) (w314 z).1
  have hi : Wall 315 187 104 := advance (b := 314) (by decide) (by decide) (weaken (E := 187) (w314 z).2.1 (by decide)) (by decide) (seed (h := 334) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 314) (w314 z).2.2 lo hi (by decide)

theorem w316 (z : Premises) : Frame 316 186 111 105 := by
  have lo : Wall 316 186 111 := advance (b := 315) (by decide) (by decide) (w315 z).1 (by decide) (seed (h := 350) (z.1.2.1.1.2.1.2.2.1) (by decide))
  have hi : Wall 316 187 105 := advance (b := 315) (by decide) (by decide) (w315 z).2.1 (by decide) (seed (h := 337) (Compact.p66794) (by decide))
  exact extend (b := 315) (w315 z).2.2 lo hi (by decide)

theorem w317 (z : Premises) : Frame 317 187 104 104 := by
  have lo : Wall 317 187 104 := advance (b := 316) (by decide) (by decide) (w316 z).2.1 (by decide) (seed (h := 336) (z.1.2.1.1.2.1.2.2.2) (by decide))
  have hi : Wall 317 188 104 := weaken lo (by decide)
  exact extend (b := 316) (w316 z).2.2 lo hi (by decide)

theorem w318 (z : Premises) : Frame 318 188 104 104 := by
  have lo : Wall 318 188 104 := carry (b := 317) (D := 187) (by decide) (by decide) (by decide) (w317 z).1
  have hi : Wall 318 189 104 := advance (b := 317) (by decide) (by decide) (weaken (E := 189) (w317 z).2.1 (by decide)) (by decide) (seed (h := 335) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 317) (w317 z).2.2 lo hi (by decide)

theorem w319 (z : Premises) : Frame 319 188 107 103 := by
  have lo : Wall 319 188 107 := advance (b := 318) (by decide) (by decide) (w318 z).1 (by decide) (seed (h := 343) (z.1.2.1.1.2.2.1.1) (by decide))
  have hi : Wall 319 189 103 := advance (b := 318) (by decide) (by decide) (w318 z).2.1 (by decide) (seed (h := 334) (Profile.pathBad 0 [420] (by decide +kernel)) (by decide))
  exact extend (b := 318) (w318 z).2.2 lo hi (by decide)

theorem w320 (z : Premises) : Frame 320 189 107 103 := by
  have lo : Wall 320 189 107 := carry (b := 319) (D := 188) (by decide) (by decide) (by decide) (w319 z).1
  have hi : Wall 320 190 103 := advance (b := 319) (by decide) (by decide) (weaken (E := 190) (w319 z).2.1 (by decide)) (by decide) (seed (h := 334) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 319) (w319 z).2.2 lo hi (by decide)

theorem w321 (z : Premises) : Frame 321 189 108 107 := by
  have lo : Wall 321 189 108 := advance (b := 320) (by decide) (by decide) (w320 z).1 (by decide) (seed (h := 346) (z.1.2.1.1.2.2.1.2.1) (by decide))
  have hi : Wall 321 190 107 := advance (b := 320) (by decide) (by decide) (w320 z).2.1 (by decide) (seed (h := 343) (Compact.p66967) (by decide))
  exact extend (b := 320) (w320 z).2.2 lo hi (by decide)

theorem w322 (z : Premises) : Frame 322 190 108 106 := by
  have lo : Wall 322 190 108 := carry (b := 321) (D := 189) (by decide) (by decide) (by decide) (w321 z).1
  have hi : Wall 322 191 106 := advance (b := 321) (by decide) (by decide) (weaken (E := 191) (w321 z).2.1 (by decide)) (by decide) (seed (h := 341) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 321) (w321 z).2.2 lo hi (by decide)

theorem w323 (z : Premises) : Frame 323 190 110 108 := by
  have lo : Wall 323 190 110 := advance (b := 322) (by decide) (by decide) (w322 z).1 (by decide) (seed (h := 351) (z.1.2.1.1.2.2.1.2.2) (by decide))
  have hi : Wall 323 191 108 := carry (b := 322) (D := 190) (by decide) (by decide) (by decide) (w322 z).1
  exact extend (b := 322) (w322 z).2.2 lo hi (by decide)

theorem w324 (z : Premises) : Frame 324 191 110 107 := by
  have lo : Wall 324 191 110 := carry (b := 323) (D := 190) (by decide) (by decide) (by decide) (w323 z).1
  have hi : Wall 324 192 107 := advance (b := 323) (by decide) (by decide) (weaken (E := 192) (w323 z).2.1 (by decide)) (by decide) (seed (h := 344) (Profile.pathBad 0 [429] (by decide +kernel)) (by decide))
  exact extend (b := 323) (w323 z).2.2 lo hi (by decide)

theorem w325 (z : Premises) : Frame 325 192 110 106 := by
  have lo : Wall 325 192 110 := carry (b := 324) (D := 191) (by decide) (by decide) (by decide) (w324 z).1
  have hi : Wall 325 193 106 := advance (b := 324) (by decide) (by decide) (weaken (E := 193) (w324 z).2.1 (by decide)) (by decide) (seed (h := 342) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 324) (w324 z).2.2 lo hi (by decide)

theorem w326 (z : Premises) : Frame 326 192 112 108 := by
  have lo : Wall 326 192 112 := advance (b := 325) (by decide) (by decide) (w325 z).1 (by decide) (seed (h := 356) (z.1.2.1.1.2.2.2.1) (by decide))
  have hi : Wall 326 193 108 := advance (b := 325) (by decide) (by decide) (w325 z).2.1 (by decide) (seed (h := 347) (Profile.pathBad 0 [432, 430] (by decide +kernel)) (by decide))
  exact extend (b := 325) (w325 z).2.2 lo hi (by decide)

theorem w327 (z : Premises) : Frame 327 193 112 108 := by
  have lo : Wall 327 193 112 := carry (b := 326) (D := 192) (by decide) (by decide) (by decide) (w326 z).1
  have hi : Wall 327 194 108 := carry (b := 326) (D := 193) (by decide) (by decide) (by decide) (w326 z).2.1
  exact extend (b := 326) (w326 z).2.2 lo hi (by decide)

theorem w328 (z : Premises) : Frame 328 193 116 112 := by
  have lo : Wall 328 193 116 := advance (b := 327) (by decide) (by decide) (w327 z).1 (by decide) (seed (h := 365) (z.1.2.1.1.2.2.2.2.1) (by decide))
  have hi : Wall 328 194 112 := carry (b := 327) (D := 193) (by decide) (by decide) (by decide) (w327 z).1
  exact extend (b := 327) (w327 z).2.2 lo hi (by decide)

theorem w329 (z : Premises) : Frame 329 194 111 111 := by
  have lo : Wall 329 194 111 := advance (b := 328) (by decide) (by decide) (w328 z).2.1 (by decide) (seed (h := 355) (z.1.2.1.1.2.2.2.2.2) (by decide))
  have hi : Wall 329 195 111 := weaken lo (by decide)
  exact extend (b := 328) (w328 z).2.2 lo hi (by decide)

theorem w330 (z : Premises) : Frame 330 195 111 110 := by
  have lo : Wall 330 195 111 := carry (b := 329) (D := 194) (by decide) (by decide) (by decide) (w329 z).1
  have hi : Wall 330 196 110 := advance (b := 329) (by decide) (by decide) (weaken (E := 196) (w329 z).2.1 (by decide)) (by decide) (seed (h := 352) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 329) (w329 z).2.2 lo hi (by decide)

theorem w331 (z : Premises) : Frame 331 195 111 109 := by
  have lo : Wall 331 195 111 := advance (b := 330) (by decide) (by decide) (w330 z).1 (by decide) (seed (h := 356) (z.1.2.1.2.1.1.1.1) (by decide))
  have hi : Wall 331 196 109 := advance (b := 330) (by decide) (by decide) (w330 z).2.1 (by decide) (seed (h := 351) (Profile.pathBad 0 [438] (by decide +kernel)) (by decide))
  exact extend (b := 330) (w330 z).2.2 lo hi (by decide)

theorem w332 (z : Premises) : Frame 332 196 111 109 := by
  have lo : Wall 332 196 111 := carry (b := 331) (D := 195) (by decide) (by decide) (by decide) (w331 z).1
  have hi : Wall 332 197 109 := advance (b := 331) (by decide) (by decide) (weaken (E := 197) (w331 z).2.1 (by decide)) (by decide) (seed (h := 351) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 331) (w331 z).2.2 lo hi (by decide)

theorem w333 (z : Premises) : Frame 333 196 115 111 := by
  have lo : Wall 333 196 115 := advance (b := 332) (by decide) (by decide) (w332 z).1 (by decide) (seed (h := 365) (z.1.2.1.2.1.1.1.2) (by decide))
  have hi : Wall 333 197 111 := carry (b := 332) (D := 196) (by decide) (by decide) (by decide) (w332 z).1
  exact extend (b := 332) (w332 z).2.2 lo hi (by decide)

theorem w334 (z : Premises) : Frame 334 197 115 111 := by
  have lo : Wall 334 197 115 := carry (b := 333) (D := 196) (by decide) (by decide) (by decide) (w333 z).1
  have hi : Wall 334 198 111 := carry (b := 333) (D := 197) (by decide) (by decide) (by decide) (w333 z).2.1
  exact extend (b := 333) (w333 z).2.2 lo hi (by decide)

theorem w335 (z : Premises) : Frame 335 198 115 110 := by
  have lo : Wall 335 198 115 := carry (b := 334) (D := 197) (by decide) (by decide) (by decide) (w334 z).1
  have hi : Wall 335 199 110 := advance (b := 334) (by decide) (by decide) (weaken (E := 199) (w334 z).2.1 (by decide)) (by decide) (seed (h := 354) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 334) (w334 z).2.2 lo hi (by decide)

theorem w336 (z : Premises) : Frame 336 198 114 109 := by
  have lo : Wall 336 198 114 := advance (b := 335) (by decide) (by decide) (w335 z).1 (by decide) (seed (h := 364) (z.1.2.1.2.1.1.2.1) (by decide))
  have hi : Wall 336 199 109 := advance (b := 335) (by decide) (by decide) (w335 z).2.1 (by decide) (seed (h := 353) (Profile.pathBad 0 [443] (by decide +kernel)) (by decide))
  exact extend (b := 335) (w335 z).2.2 lo hi (by decide)

theorem w337 (z : Premises) : Frame 337 199 114 108 := by
  have lo : Wall 337 199 114 := carry (b := 336) (D := 198) (by decide) (by decide) (by decide) (w336 z).1
  have hi : Wall 337 200 108 := advance (b := 336) (by decide) (by decide) (weaken (E := 200) (w336 z).2.1 (by decide)) (by decide) (seed (h := 351) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 336) (w336 z).2.2 lo hi (by decide)

theorem w338 (z : Premises) : Frame 338 199 115 113 := by
  have lo : Wall 338 199 115 := advance (b := 337) (by decide) (by decide) (w337 z).1 (by decide) (seed (h := 367) (z.1.2.1.2.1.1.2.2.1) (by decide))
  have hi : Wall 338 200 113 := advance (b := 337) (by decide) (by decide) (w337 z).2.1 (by decide) (seed (h := 362) (Compact.p67145) (by decide))
  exact extend (b := 337) (w337 z).2.2 lo hi (by decide)

theorem w339 (z : Premises) : Frame 339 200 115 113 := by
  have lo : Wall 339 200 115 := carry (b := 338) (D := 199) (by decide) (by decide) (by decide) (w338 z).1
  have hi : Wall 339 201 113 := advance (b := 338) (by decide) (by decide) (weaken (E := 201) (w338 z).2.1 (by decide)) (by decide) (seed (h := 362) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 338) (w338 z).2.2 lo hi (by decide)

theorem w340 (z : Premises) : Frame 340 200 120 115 := by
  have lo : Wall 340 200 120 := advance (b := 339) (by decide) (by decide) (w339 z).1 (by decide) (seed (h := 378) (z.1.2.1.2.1.1.2.2.2) (by decide))
  have hi : Wall 340 201 115 := carry (b := 339) (D := 200) (by decide) (by decide) (by decide) (w339 z).1
  exact extend (b := 339) (w339 z).2.2 lo hi (by decide)

theorem w341 (z : Premises) : Frame 341 201 114 114 := by
  have lo : Wall 341 201 114 := advance (b := 340) (by decide) (by decide) (w340 z).2.1 (by decide) (seed (h := 366) (z.1.2.1.2.1.2.1.1) (by decide))
  have hi : Wall 341 202 114 := weaken lo (by decide)
  exact extend (b := 340) (w340 z).2.2 lo hi (by decide)

theorem w342 (z : Premises) : Frame 342 202 114 114 := by
  have lo : Wall 342 202 114 := carry (b := 341) (D := 201) (by decide) (by decide) (by decide) (w341 z).1
  have hi : Wall 342 203 114 := advance (b := 341) (by decide) (by decide) (weaken (E := 203) (w341 z).2.1 (by decide)) (by decide) (seed (h := 365) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 341) (w341 z).2.2 lo hi (by decide)

theorem w343 (z : Premises) : Frame 343 202 117 113 := by
  have lo : Wall 343 202 117 := advance (b := 342) (by decide) (by decide) (w342 z).1 (by decide) (seed (h := 373) (z.1.2.1.2.1.2.1.2.1) (by decide))
  have hi : Wall 343 203 113 := advance (b := 342) (by decide) (by decide) (w342 z).2.1 (by decide) (seed (h := 364) (Profile.pathBad 0 [454, 452] (by decide +kernel)) (by decide))
  exact extend (b := 342) (w342 z).2.2 lo hi (by decide)

theorem w344 (z : Premises) : Frame 344 203 117 113 := by
  have lo : Wall 344 203 117 := carry (b := 343) (D := 202) (by decide) (by decide) (by decide) (w343 z).1
  have hi : Wall 344 204 113 := carry (b := 343) (D := 203) (by decide) (by decide) (by decide) (w343 z).2.1
  exact extend (b := 343) (w343 z).2.2 lo hi (by decide)

theorem w345 (z : Premises) : Frame 345 203 121 117 := by
  have lo : Wall 345 203 121 := advance (b := 344) (by decide) (by decide) (w344 z).1 (by decide) (seed (h := 382) (z.1.2.1.2.1.2.1.2.2) (by decide))
  have hi : Wall 345 204 117 := carry (b := 344) (D := 203) (by decide) (by decide) (by decide) (w344 z).1
  exact extend (b := 344) (w344 z).2.2 lo hi (by decide)

theorem w346 (z : Premises) : Frame 346 204 116 116 := by
  have lo : Wall 346 204 116 := advance (b := 345) (by decide) (by decide) (w345 z).2.1 (by decide) (seed (h := 372) (z.1.2.1.2.1.2.2.1) (by decide))
  have hi : Wall 346 205 116 := weaken lo (by decide)
  exact extend (b := 345) (w345 z).2.2 lo hi (by decide)

theorem w347 (z : Premises) : Frame 347 205 116 115 := by
  have lo : Wall 347 205 116 := carry (b := 346) (D := 204) (by decide) (by decide) (by decide) (w346 z).1
  have hi : Wall 347 206 115 := advance (b := 346) (by decide) (by decide) (weaken (E := 206) (w346 z).2.1 (by decide)) (by decide) (seed (h := 369) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 346) (w346 z).2.2 lo hi (by decide)

theorem w348 (z : Premises) : Frame 348 205 118 114 := by
  have lo : Wall 348 205 118 := advance (b := 347) (by decide) (by decide) (w347 z).1 (by decide) (seed (h := 377) (z.1.2.1.2.1.2.2.2.1) (by decide))
  have hi : Wall 348 206 114 := advance (b := 347) (by decide) (by decide) (w347 z).2.1 (by decide) (seed (h := 368) (Profile.pathBad 0 [460] (by decide +kernel)) (by decide))
  exact extend (b := 347) (w347 z).2.2 lo hi (by decide)

theorem w349 (z : Premises) : Frame 349 206 118 113 := by
  have lo : Wall 349 206 118 := carry (b := 348) (D := 205) (by decide) (by decide) (by decide) (w348 z).1
  have hi : Wall 349 207 113 := advance (b := 348) (by decide) (by decide) (weaken (E := 207) (w348 z).2.1 (by decide)) (by decide) (seed (h := 366) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 348) (w348 z).2.2 lo hi (by decide)

theorem w350 (z : Premises) : Frame 350 206 122 118 := by
  have lo : Wall 350 206 122 := advance (b := 349) (by decide) (by decide) (w349 z).1 (by decide) (seed (h := 386) (z.1.2.1.2.1.2.2.2.2) (by decide))
  have hi : Wall 350 207 118 := carry (b := 349) (D := 206) (by decide) (by decide) (by decide) (w349 z).1
  exact extend (b := 349) (w349 z).2.2 lo hi (by decide)

theorem w351 (z : Premises) : Frame 351 207 117 117 := by
  have lo : Wall 351 207 117 := advance (b := 350) (by decide) (by decide) (w350 z).2.1 (by decide) (seed (h := 376) (z.1.2.1.2.2.1.1.1) (by decide))
  have hi : Wall 351 208 117 := weaken lo (by decide)
  exact extend (b := 350) (w350 z).2.2 lo hi (by decide)

theorem w352 (z : Premises) : Frame 352 208 117 116 := by
  have lo : Wall 352 208 117 := carry (b := 351) (D := 207) (by decide) (by decide) (by decide) (w351 z).1
  have hi : Wall 352 209 116 := advance (b := 351) (by decide) (by decide) (weaken (E := 209) (w351 z).2.1 (by decide)) (by decide) (seed (h := 373) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 351) (w351 z).2.2 lo hi (by decide)

theorem w353 (z : Premises) : Frame 353 208 119 115 := by
  have lo : Wall 353 208 119 := advance (b := 352) (by decide) (by decide) (w352 z).1 (by decide) (seed (h := 381) (z.1.2.1.2.2.1.1.2) (by decide))
  have hi : Wall 353 209 115 := advance (b := 352) (by decide) (by decide) (w352 z).2.1 (by decide) (seed (h := 372) (Profile.pathBad 0 [466] (by decide +kernel)) (by decide))
  exact extend (b := 352) (w352 z).2.2 lo hi (by decide)

theorem w354 (z : Premises) : Frame 354 209 119 114 := by
  have lo : Wall 354 209 119 := carry (b := 353) (D := 208) (by decide) (by decide) (by decide) (w353 z).1
  have hi : Wall 354 210 114 := advance (b := 353) (by decide) (by decide) (weaken (E := 210) (w353 z).2.1 (by decide)) (by decide) (seed (h := 370) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 353) (w353 z).2.2 lo hi (by decide)

theorem w355 (z : Premises) : Frame 355 209 121 119 := by
  have lo : Wall 355 209 121 := advance (b := 354) (by decide) (by decide) (w354 z).1 (by decide) (seed (h := 386) (z.1.2.1.2.2.1.2.1) (by decide))
  have hi : Wall 355 210 119 := carry (b := 354) (D := 209) (by decide) (by decide) (by decide) (w354 z).1
  exact extend (b := 354) (w354 z).2.2 lo hi (by decide)

theorem w356 (z : Premises) : Frame 356 210 121 119 := by
  have lo : Wall 356 210 121 := carry (b := 355) (D := 209) (by decide) (by decide) (by decide) (w355 z).1
  have hi : Wall 356 211 119 := advance (b := 355) (by decide) (by decide) (weaken (E := 211) (w355 z).2.1 (by decide)) (by decide) (seed (h := 381) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 355) (w355 z).2.2 lo hi (by decide)

theorem w357 (z : Premises) : Frame 357 210 123 121 := by
  have lo : Wall 357 210 123 := advance (b := 356) (by decide) (by decide) (w356 z).1 (by decide) (seed (h := 391) (z.1.2.1.2.2.1.2.2.1) (by decide))
  have hi : Wall 357 211 121 := carry (b := 356) (D := 210) (by decide) (by decide) (by decide) (w356 z).1
  exact extend (b := 356) (w356 z).2.2 lo hi (by decide)

theorem w358 (z : Premises) : Frame 358 211 123 120 := by
  have lo : Wall 358 211 123 := carry (b := 357) (D := 210) (by decide) (by decide) (by decide) (w357 z).1
  have hi : Wall 358 212 120 := advance (b := 357) (by decide) (by decide) (weaken (E := 212) (w357 z).2.1 (by decide)) (by decide) (seed (h := 384) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 357) (w357 z).2.2 lo hi (by decide)

theorem w359 (z : Premises) : Frame 359 212 123 120 := by
  have lo : Wall 359 212 123 := carry (b := 358) (D := 211) (by decide) (by decide) (by decide) (w358 z).1
  have hi : Wall 359 213 120 := advance (b := 358) (by decide) (by decide) (weaken (E := 213) (w358 z).2.1 (by decide)) (by decide) (seed (h := 384) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 358) (w358 z).2.2 lo hi (by decide)

theorem w360 (z : Premises) : Frame 360 212 122 119 := by
  have lo : Wall 360 212 122 := advance (b := 359) (by decide) (by decide) (w359 z).1 (by decide) (seed (h := 390) (z.1.2.1.2.2.1.2.2.2) (by decide))
  have hi : Wall 360 213 119 := advance (b := 359) (by decide) (by decide) (w359 z).2.1 (by decide) (seed (h := 383) (Profile.pathBad 0 [477] (by decide +kernel)) (by decide))
  exact extend (b := 359) (w359 z).2.2 lo hi (by decide)

theorem w361 (z : Premises) : Frame 361 213 122 119 := by
  have lo : Wall 361 213 122 := carry (b := 360) (D := 212) (by decide) (by decide) (by decide) (w360 z).1
  have hi : Wall 361 214 119 := advance (b := 360) (by decide) (by decide) (weaken (E := 214) (w360 z).2.1 (by decide)) (by decide) (seed (h := 383) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 360) (w360 z).2.2 lo hi (by decide)

theorem w362 (z : Premises) : Frame 362 213 126 122 := by
  have lo : Wall 362 213 126 := advance (b := 361) (by decide) (by decide) (w361 z).1 (by decide) (seed (h := 399) (z.1.2.1.2.2.2.1.1) (by decide))
  have hi : Wall 362 214 122 := carry (b := 361) (D := 213) (by decide) (by decide) (by decide) (w361 z).1
  exact extend (b := 361) (w361 z).2.2 lo hi (by decide)

theorem w363 (z : Premises) : Frame 363 214 121 121 := by
  have lo : Wall 363 214 121 := advance (b := 362) (by decide) (by decide) (w362 z).2.1 (by decide) (seed (h := 389) (z.1.2.1.2.2.2.1.2.1) (by decide))
  have hi : Wall 363 215 121 := weaken lo (by decide)
  exact extend (b := 362) (w362 z).2.2 lo hi (by decide)

theorem w364 (z : Premises) : Frame 364 215 121 120 := by
  have lo : Wall 364 215 121 := carry (b := 363) (D := 214) (by decide) (by decide) (by decide) (w363 z).1
  have hi : Wall 364 216 120 := advance (b := 363) (by decide) (by decide) (weaken (E := 216) (w363 z).2.1 (by decide)) (by decide) (seed (h := 386) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 363) (w363 z).2.2 lo hi (by decide)

theorem w365 (z : Premises) : Frame 365 215 123 119 := by
  have lo : Wall 365 215 123 := advance (b := 364) (by decide) (by decide) (w364 z).1 (by decide) (seed (h := 394) (z.1.2.1.2.2.2.1.2.2) (by decide))
  have hi : Wall 365 216 119 := advance (b := 364) (by decide) (by decide) (w364 z).2.1 (by decide) (seed (h := 385) (Profile.pathBad 0 [482] (by decide +kernel)) (by decide))
  exact extend (b := 364) (w364 z).2.2 lo hi (by decide)

theorem w366 (z : Premises) : Frame 366 216 123 118 := by
  have lo : Wall 366 216 123 := carry (b := 365) (D := 215) (by decide) (by decide) (by decide) (w365 z).1
  have hi : Wall 366 217 118 := advance (b := 365) (by decide) (by decide) (weaken (E := 217) (w365 z).2.1 (by decide)) (by decide) (seed (h := 383) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 365) (w365 z).2.2 lo hi (by decide)

theorem w367 (z : Premises) : Frame 367 216 127 123 := by
  have lo : Wall 367 216 127 := advance (b := 366) (by decide) (by decide) (w366 z).1 (by decide) (seed (h := 403) (z.1.2.1.2.2.2.2.1) (by decide))
  have hi : Wall 367 217 123 := carry (b := 366) (D := 216) (by decide) (by decide) (by decide) (w366 z).1
  exact extend (b := 366) (w366 z).2.2 lo hi (by decide)

theorem w368 (z : Premises) : Frame 368 217 123 122 := by
  have lo : Wall 368 217 123 := advance (b := 367) (by decide) (by decide) (w367 z).2.1 (by decide) (seed (h := 395) (z.1.2.1.2.2.2.2.2.1) (by decide))
  have hi : Wall 368 218 122 := advance (b := 367) (by decide) (by decide) (weaken (E := 218) (w367 z).2.1 (by decide)) (by decide) (seed (h := 392) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 367) (w367 z).2.2 lo hi (by decide)

theorem w369 (z : Premises) : Frame 369 218 123 121 := by
  have lo : Wall 369 218 123 := carry (b := 368) (D := 217) (by decide) (by decide) (by decide) (w368 z).1
  have hi : Wall 369 219 121 := advance (b := 368) (by decide) (by decide) (weaken (E := 219) (w368 z).2.1 (by decide)) (by decide) (seed (h := 390) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 368) (w368 z).2.2 lo hi (by decide)

theorem w370 (z : Premises) : Frame 370 218 125 120 := by
  have lo : Wall 370 218 125 := advance (b := 369) (by decide) (by decide) (w369 z).1 (by decide) (seed (h := 400) (z.1.2.1.2.2.2.2.2.2) (by decide))
  have hi : Wall 370 219 120 := advance (b := 369) (by decide) (by decide) (w369 z).2.1 (by decide) (seed (h := 389) (Profile.pathBad 0 [488] (by decide +kernel)) (by decide))
  exact extend (b := 369) (w369 z).2.2 lo hi (by decide)

theorem w371 (z : Premises) : Frame 371 219 125 119 := by
  have lo : Wall 371 219 125 := carry (b := 370) (D := 218) (by decide) (by decide) (by decide) (w370 z).1
  have hi : Wall 371 220 119 := advance (b := 370) (by decide) (by decide) (weaken (E := 220) (w370 z).2.1 (by decide)) (by decide) (seed (h := 387) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 370) (w370 z).2.2 lo hi (by decide)

theorem w372 (z : Premises) : Frame 372 219 127 123 := by
  have lo : Wall 372 219 127 := advance (b := 371) (by decide) (by decide) (w371 z).1 (by decide) (seed (h := 405) (z.1.2.2.1.1.1.1.1) (by decide))
  have hi : Wall 372 220 123 := advance (b := 371) (by decide) (by decide) (w371 z).2.1 (by decide) (seed (h := 396) (Profile.pathBad 0 [493, 491] (by decide +kernel)) (by decide))
  exact extend (b := 371) (w371 z).2.2 lo hi (by decide)

theorem w373 (z : Premises) : Frame 373 220 127 123 := by
  have lo : Wall 373 220 127 := carry (b := 372) (D := 219) (by decide) (by decide) (by decide) (w372 z).1
  have hi : Wall 373 221 123 := advance (b := 372) (by decide) (by decide) (weaken (E := 221) (w372 z).2.1 (by decide)) (by decide) (seed (h := 396) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 372) (w372 z).2.2 lo hi (by decide)

theorem w374 (z : Premises) : Frame 374 220 131 127 := by
  have lo : Wall 374 220 131 := advance (b := 373) (by decide) (by decide) (w373 z).1 (by decide) (seed (h := 414) (z.1.2.2.1.1.1.1.2) (by decide))
  have hi : Wall 374 221 127 := carry (b := 373) (D := 220) (by decide) (by decide) (by decide) (w373 z).1
  exact extend (b := 373) (w373 z).2.2 lo hi (by decide)

theorem w375 (z : Premises) : Frame 375 221 128 126 := by
  have lo : Wall 375 221 128 := advance (b := 374) (by decide) (by decide) (w374 z).2.1 (by decide) (seed (h := 408) (z.1.2.2.1.1.1.2.1) (by decide))
  have hi : Wall 375 222 126 := advance (b := 374) (by decide) (by decide) (weaken (E := 222) (w374 z).2.1 (by decide)) (by decide) (seed (h := 403) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 374) (w374 z).2.2 lo hi (by decide)

theorem w376 (z : Premises) : Frame 376 222 128 125 := by
  have lo : Wall 376 222 128 := carry (b := 375) (D := 221) (by decide) (by decide) (by decide) (w375 z).1
  have hi : Wall 376 223 125 := advance (b := 375) (by decide) (by decide) (weaken (E := 223) (w375 z).2.1 (by decide)) (by decide) (seed (h := 401) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 375) (w375 z).2.2 lo hi (by decide)

theorem w377 (z : Premises) : Frame 377 222 128 124 := by
  have lo : Wall 377 222 128 := advance (b := 376) (by decide) (by decide) (w376 z).1 (by decide) (seed (h := 409) (z.1.2.2.1.1.1.2.2.1) (by decide))
  have hi : Wall 377 223 124 := advance (b := 376) (by decide) (by decide) (w376 z).2.1 (by decide) (seed (h := 400) (Profile.pathBad 0 [499] (by decide +kernel)) (by decide))
  exact extend (b := 376) (w376 z).2.2 lo hi (by decide)

theorem w378 (z : Premises) : Frame 378 223 128 124 := by
  have lo : Wall 378 223 128 := carry (b := 377) (D := 222) (by decide) (by decide) (by decide) (w377 z).1
  have hi : Wall 378 224 124 := carry (b := 377) (D := 223) (by decide) (by decide) (by decide) (w377 z).2.1
  exact extend (b := 377) (w377 z).2.2 lo hi (by decide)

theorem w379 (z : Premises) : Frame 379 223 132 128 := by
  have lo : Wall 379 223 132 := advance (b := 378) (by decide) (by decide) (w378 z).1 (by decide) (seed (h := 418) (z.1.2.2.1.1.1.2.2.2) (by decide))
  have hi : Wall 379 224 128 := carry (b := 378) (D := 223) (by decide) (by decide) (by decide) (w378 z).1
  exact extend (b := 378) (w378 z).2.2 lo hi (by decide)

theorem w380 (z : Premises) : Frame 380 224 127 127 := by
  have lo : Wall 380 224 127 := advance (b := 379) (by decide) (by decide) (w379 z).2.1 (by decide) (seed (h := 408) (z.1.2.2.1.1.2.1.1) (by decide))
  have hi : Wall 380 225 127 := weaken lo (by decide)
  exact extend (b := 379) (w379 z).2.2 lo hi (by decide)

theorem w381 (z : Premises) : Frame 381 225 127 126 := by
  have lo : Wall 381 225 127 := carry (b := 380) (D := 224) (by decide) (by decide) (by decide) (w380 z).1
  have hi : Wall 381 226 126 := advance (b := 380) (by decide) (by decide) (weaken (E := 226) (w380 z).2.1 (by decide)) (by decide) (seed (h := 405) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 380) (w380 z).2.2 lo hi (by decide)

theorem w382 (z : Premises) : Frame 382 225 129 125 := by
  have lo : Wall 382 225 129 := advance (b := 381) (by decide) (by decide) (w381 z).1 (by decide) (seed (h := 413) (z.1.2.2.1.1.2.1.2.1) (by decide))
  have hi : Wall 382 226 125 := advance (b := 381) (by decide) (by decide) (w381 z).2.1 (by decide) (seed (h := 404) (Profile.pathBad 0 [505] (by decide +kernel)) (by decide))
  exact extend (b := 381) (w381 z).2.2 lo hi (by decide)

theorem w383 (z : Premises) : Frame 383 226 129 124 := by
  have lo : Wall 383 226 129 := carry (b := 382) (D := 225) (by decide) (by decide) (by decide) (w382 z).1
  have hi : Wall 383 227 124 := advance (b := 382) (by decide) (by decide) (weaken (E := 227) (w382 z).2.1 (by decide)) (by decide) (seed (h := 402) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 382) (w382 z).2.2 lo hi (by decide)

theorem w384 (z : Premises) : Frame 384 226 131 129 := by
  have lo : Wall 384 226 131 := advance (b := 383) (by decide) (by decide) (w383 z).1 (by decide) (seed (h := 418) (z.1.2.2.1.1.2.1.2.2) (by decide))
  have hi : Wall 384 227 129 := carry (b := 383) (D := 226) (by decide) (by decide) (by decide) (w383 z).1
  exact extend (b := 383) (w383 z).2.2 lo hi (by decide)

theorem w385 (z : Premises) : Frame 385 227 131 129 := by
  have lo : Wall 385 227 131 := carry (b := 384) (D := 226) (by decide) (by decide) (by decide) (w384 z).1
  have hi : Wall 385 228 129 := advance (b := 384) (by decide) (by decide) (weaken (E := 228) (w384 z).2.1 (by decide)) (by decide) (seed (h := 413) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 384) (w384 z).2.2 lo hi (by decide)

theorem w386 (z : Premises) : Frame 386 228 131 128 := by
  have lo : Wall 386 228 131 := carry (b := 385) (D := 227) (by decide) (by decide) (by decide) (w385 z).1
  have hi : Wall 386 229 128 := advance (b := 385) (by decide) (by decide) (weaken (E := 229) (w385 z).2.1 (by decide)) (by decide) (seed (h := 411) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 385) (w385 z).2.2 lo hi (by decide)

theorem w387 (z : Premises) : Frame 387 228 130 127 := by
  have lo : Wall 387 228 130 := advance (b := 386) (by decide) (by decide) (w386 z).1 (by decide) (seed (h := 417) (z.1.2.2.1.1.2.2.1) (by decide))
  have hi : Wall 387 229 127 := advance (b := 386) (by decide) (by decide) (w386 z).2.1 (by decide) (seed (h := 410) (Profile.pathBad 0 [512] (by decide +kernel)) (by decide))
  exact extend (b := 386) (w386 z).2.2 lo hi (by decide)

theorem w388 (z : Premises) : Frame 388 229 130 126 := by
  have lo : Wall 388 229 130 := carry (b := 387) (D := 228) (by decide) (by decide) (by decide) (w387 z).1
  have hi : Wall 388 230 126 := advance (b := 387) (by decide) (by decide) (weaken (E := 230) (w387 z).2.1 (by decide)) (by decide) (seed (h := 408) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 387) (w387 z).2.2 lo hi (by decide)

theorem w389 (z : Premises) : Frame 389 229 134 128 := by
  have lo : Wall 389 229 134 := advance (b := 388) (by decide) (by decide) (w388 z).1 (by decide) (seed (h := 426) (z.1.2.2.1.1.2.2.2.1) (by decide))
  have hi : Wall 389 230 128 := advance (b := 388) (by decide) (by decide) (w388 z).2.1 (by decide) (seed (h := 413) (Profile.pathBad 0 [515, 513] (by decide +kernel)) (by decide))
  exact extend (b := 388) (w388 z).2.2 lo hi (by decide)

theorem w390 (z : Premises) : Frame 390 230 134 128 := by
  have lo : Wall 390 230 134 := carry (b := 389) (D := 229) (by decide) (by decide) (by decide) (w389 z).1
  have hi : Wall 390 231 128 := carry (b := 389) (D := 230) (by decide) (by decide) (by decide) (w389 z).2.1
  exact extend (b := 389) (w389 z).2.2 lo hi (by decide)

theorem w391 (z : Premises) : Frame 391 230 138 134 := by
  have lo : Wall 391 230 138 := advance (b := 390) (by decide) (by decide) (w390 z).1 (by decide) (seed (h := 435) (z.1.2.2.1.1.2.2.2.2) (by decide))
  have hi : Wall 391 231 134 := carry (b := 390) (D := 230) (by decide) (by decide) (by decide) (w390 z).1
  exact extend (b := 390) (w390 z).2.2 lo hi (by decide)

theorem w392 (z : Premises) : Frame 392 231 134 133 := by
  have lo : Wall 392 231 134 := advance (b := 391) (by decide) (by decide) (w391 z).2.1 (by decide) (seed (h := 427) (z.1.2.2.1.2.1.1.1) (by decide))
  have hi : Wall 392 232 133 := advance (b := 391) (by decide) (by decide) (weaken (E := 232) (w391 z).2.1 (by decide)) (by decide) (seed (h := 424) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 391) (w391 z).2.2 lo hi (by decide)

theorem w393 (z : Premises) : Frame 393 232 134 132 := by
  have lo : Wall 393 232 134 := carry (b := 392) (D := 231) (by decide) (by decide) (by decide) (w392 z).1
  have hi : Wall 393 233 132 := advance (b := 392) (by decide) (by decide) (weaken (E := 233) (w392 z).2.1 (by decide)) (by decide) (seed (h := 422) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 392) (w392 z).2.2 lo hi (by decide)

theorem w394 (z : Premises) : Frame 394 232 134 131 := by
  have lo : Wall 394 232 134 := advance (b := 393) (by decide) (by decide) (w393 z).1 (by decide) (seed (h := 428) (z.1.2.2.1.2.1.1.2) (by decide))
  have hi : Wall 394 233 131 := advance (b := 393) (by decide) (by decide) (w393 z).2.1 (by decide) (seed (h := 421) (Profile.pathBad 0 [523] (by decide +kernel)) (by decide))
  exact extend (b := 393) (w393 z).2.2 lo hi (by decide)

theorem w395 (z : Premises) : Frame 395 233 134 131 := by
  have lo : Wall 395 233 134 := carry (b := 394) (D := 232) (by decide) (by decide) (by decide) (w394 z).1
  have hi : Wall 395 234 131 := carry (b := 394) (D := 233) (by decide) (by decide) (by decide) (w394 z).2.1
  exact extend (b := 394) (w394 z).2.2 lo hi (by decide)

theorem w396 (z : Premises) : Frame 396 233 138 134 := by
  have lo : Wall 396 233 138 := advance (b := 395) (by decide) (by decide) (w395 z).1 (by decide) (seed (h := 437) (z.1.2.2.1.2.1.2.1) (by decide))
  have hi : Wall 396 234 134 := carry (b := 395) (D := 233) (by decide) (by decide) (by decide) (w395 z).1
  exact extend (b := 395) (w395 z).2.2 lo hi (by decide)

theorem w397 (z : Premises) : Frame 397 234 138 133 := by
  have lo : Wall 397 234 138 := carry (b := 396) (D := 233) (by decide) (by decide) (by decide) (w396 z).1
  have hi : Wall 397 235 133 := advance (b := 396) (by decide) (by decide) (weaken (E := 235) (w396 z).2.1 (by decide)) (by decide) (seed (h := 426) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 396) (w396 z).2.2 lo hi (by decide)

theorem w398 (z : Premises) : Frame 398 235 132 132 := by
  have lo : Wall 398 235 132 := advance (b := 397) (by decide) (by decide) (w397 z).2.1 (by decide) (seed (h := 425) (z.1.2.2.1.2.1.2.2.1) (by decide))
  have hi : Wall 398 236 132 := weaken lo (by decide)
  exact extend (b := 397) (w397 z).2.2 lo hi (by decide)

theorem w399 (z : Premises) : Frame 399 235 134 131 := by
  have lo : Wall 399 235 134 := advance (b := 398) (by decide) (by decide) (w398 z).1 (by decide) (seed (h := 430) (z.1.2.2.1.2.1.2.2.2) (by decide))
  have hi : Wall 399 236 131 := advance (b := 398) (by decide) (by decide) (w398 z).2.1 (by decide) (seed (h := 423) (Profile.pathBad 0 [528] (by decide +kernel)) (by decide))
  exact extend (b := 398) (w398 z).2.2 lo hi (by decide)

theorem w400 (z : Premises) : Frame 400 236 134 130 := by
  have lo : Wall 400 236 134 := carry (b := 399) (D := 235) (by decide) (by decide) (by decide) (w399 z).1
  have hi : Wall 400 237 130 := advance (b := 399) (by decide) (by decide) (weaken (E := 237) (w399 z).2.1 (by decide)) (by decide) (seed (h := 421) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 399) (w399 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
