import Band400
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w401 (z : Premises) : Frame 401 236 139 134 := by
  have lo : Wall 401 236 139 := advance (b := 400) (by decide) (by decide) (w400 z).1 (by decide) (seed (h := 441) (z.1.2.2.1.2.2.1.1) (by decide))
  have hi : Wall 401 237 134 := carry (b := 400) (D := 236) (by decide) (by decide) (by decide) (w400 z).1
  exact extend (b := 400) (w400 z).2.2 lo hi (by decide)

theorem w402 (z : Premises) : Frame 402 237 139 133 := by
  have lo : Wall 402 237 139 := carry (b := 401) (D := 236) (by decide) (by decide) (by decide) (w401 z).1
  have hi : Wall 402 238 133 := advance (b := 401) (by decide) (by decide) (weaken (E := 238) (w401 z).2.1 (by decide)) (by decide) (seed (h := 428) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 401) (w401 z).2.2 lo hi (by decide)

theorem w403 (z : Premises) : Frame 403 238 133 132 := by
  have lo : Wall 403 238 133 := advance (b := 402) (by decide) (by decide) (w402 z).2.1 (by decide) (seed (h := 429) (z.1.2.2.1.2.2.1.2.1) (by decide))
  have hi : Wall 403 239 132 := advance (b := 402) (by decide) (by decide) (weaken (E := 239) (w402 z).2.1 (by decide)) (by decide) (seed (h := 426) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 402) (w402 z).2.2 lo hi (by decide)

theorem w404 (z : Premises) : Frame 404 238 136 131 := by
  have lo : Wall 404 238 136 := advance (b := 403) (by decide) (by decide) (w403 z).1 (by decide) (seed (h := 436) (z.1.2.2.1.2.2.1.2.2) (by decide))
  have hi : Wall 404 239 131 := advance (b := 403) (by decide) (by decide) (w403 z).2.1 (by decide) (seed (h := 425) (Profile.pathBad 0 [533] (by decide +kernel)) (by decide))
  exact extend (b := 403) (w403 z).2.2 lo hi (by decide)

theorem w405 (z : Premises) : Frame 405 239 136 130 := by
  have lo : Wall 405 239 136 := carry (b := 404) (D := 238) (by decide) (by decide) (by decide) (w404 z).1
  have hi : Wall 405 240 130 := advance (b := 404) (by decide) (by decide) (weaken (E := 240) (w404 z).2.1 (by decide)) (by decide) (seed (h := 423) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 404) (w404 z).2.2 lo hi (by decide)

theorem w406 (z : Premises) : Frame 406 239 139 132 := by
  have lo : Wall 406 239 139 := advance (b := 405) (by decide) (by decide) (w405 z).1 (by decide) (seed (h := 443) (z.1.2.2.1.2.2.2.1) (by decide))
  have hi : Wall 406 240 132 := advance (b := 405) (by decide) (by decide) (w405 z).2.1 (by decide) (seed (h := 428) (Profile.pathBad 0 [536] (by decide +kernel)) (by decide))
  exact extend (b := 405) (w405 z).2.2 lo hi (by decide)

theorem w407 (z : Premises) : Frame 407 240 139 131 := by
  have lo : Wall 407 240 139 := carry (b := 406) (D := 239) (by decide) (by decide) (by decide) (w406 z).1
  have hi : Wall 407 241 131 := advance (b := 406) (by decide) (by decide) (weaken (E := 241) (w406 z).2.1 (by decide)) (by decide) (seed (h := 426) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 406) (w406 z).2.2 lo hi (by decide)

theorem w408 (z : Premises) : Frame 408 240 143 139 := by
  have lo : Wall 408 240 143 := advance (b := 407) (by decide) (by decide) (w407 z).1 (by decide) (seed (h := 452) (z.1.2.2.1.2.2.2.2.1) (by decide))
  have hi : Wall 408 241 139 := carry (b := 407) (D := 240) (by decide) (by decide) (by decide) (w407 z).1
  exact extend (b := 407) (w407 z).2.2 lo hi (by decide)

theorem w409 (z : Premises) : Frame 409 241 139 138 := by
  have lo : Wall 409 241 139 := advance (b := 408) (by decide) (by decide) (w408 z).2.1 (by decide) (seed (h := 444) (z.1.2.2.1.2.2.2.2.2) (by decide))
  have hi : Wall 409 242 138 := advance (b := 408) (by decide) (by decide) (weaken (E := 242) (w408 z).2.1 (by decide)) (by decide) (seed (h := 441) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 408) (w408 z).2.2 lo hi (by decide)

theorem w410 (z : Premises) : Frame 410 242 139 137 := by
  have lo : Wall 410 242 139 := carry (b := 409) (D := 241) (by decide) (by decide) (by decide) (w409 z).1
  have hi : Wall 410 243 137 := advance (b := 409) (by decide) (by decide) (weaken (E := 243) (w409 z).2.1 (by decide)) (by decide) (seed (h := 439) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 409) (w409 z).2.2 lo hi (by decide)

theorem w411 (z : Premises) : Frame 411 242 139 136 := by
  have lo : Wall 411 242 139 := advance (b := 410) (by decide) (by decide) (w410 z).1 (by decide) (seed (h := 445) (z.1.2.2.2.1.1.1.1) (by decide))
  have hi : Wall 411 243 136 := advance (b := 410) (by decide) (by decide) (w410 z).2.1 (by decide) (seed (h := 438) (Profile.pathBad 0 [545] (by decide +kernel)) (by decide))
  exact extend (b := 410) (w410 z).2.2 lo hi (by decide)

theorem w412 (z : Premises) : Frame 412 243 139 136 := by
  have lo : Wall 412 243 139 := carry (b := 411) (D := 242) (by decide) (by decide) (by decide) (w411 z).1
  have hi : Wall 412 244 136 := advance (b := 411) (by decide) (by decide) (weaken (E := 244) (w411 z).2.1 (by decide)) (by decide) (seed (h := 438) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 411) (w411 z).2.2 lo hi (by decide)

theorem w413 (z : Premises) : Frame 413 243 143 139 := by
  have lo : Wall 413 243 143 := advance (b := 412) (by decide) (by decide) (w412 z).1 (by decide) (seed (h := 454) (z.1.2.2.2.1.1.1.2) (by decide))
  have hi : Wall 413 244 139 := carry (b := 412) (D := 243) (by decide) (by decide) (by decide) (w412 z).1
  exact extend (b := 412) (w412 z).2.2 lo hi (by decide)

theorem w414 (z : Premises) : Frame 414 244 143 139 := by
  have lo : Wall 414 244 143 := carry (b := 413) (D := 243) (by decide) (by decide) (by decide) (w413 z).1
  have hi : Wall 414 245 139 := advance (b := 413) (by decide) (by decide) (weaken (E := 245) (w413 z).2.1 (by decide)) (by decide) (seed (h := 445) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 413) (w413 z).2.2 lo hi (by decide)

theorem w415 (z : Premises) : Frame 415 245 143 139 := by
  have lo : Wall 415 245 143 := carry (b := 414) (D := 244) (by decide) (by decide) (by decide) (w414 z).1
  have hi : Wall 415 246 139 := advance (b := 414) (by decide) (by decide) (weaken (E := 246) (w414 z).2.1 (by decide)) (by decide) (seed (h := 445) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 414) (w414 z).2.2 lo hi (by decide)

theorem w416 (z : Premises) : Frame 416 245 142 138 := by
  have lo : Wall 416 245 142 := advance (b := 415) (by decide) (by decide) (w415 z).1 (by decide) (seed (h := 453) (z.1.2.2.2.1.1.2.1) (by decide))
  have hi : Wall 416 246 138 := advance (b := 415) (by decide) (by decide) (w415 z).2.1 (by decide) (seed (h := 444) (Profile.pathBad 0 [552] (by decide +kernel)) (by decide))
  exact extend (b := 415) (w415 z).2.2 lo hi (by decide)

theorem w417 (z : Premises) : Frame 417 246 142 138 := by
  have lo : Wall 417 246 142 := carry (b := 416) (D := 245) (by decide) (by decide) (by decide) (w416 z).1
  have hi : Wall 417 247 138 := advance (b := 416) (by decide) (by decide) (weaken (E := 247) (w416 z).2.1 (by decide)) (by decide) (seed (h := 444) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 416) (w416 z).2.2 lo hi (by decide)

theorem w418 (z : Premises) : Frame 418 246 144 138 := by
  have lo : Wall 418 246 144 := advance (b := 417) (by decide) (by decide) (w417 z).1 (by decide) (seed (h := 458) (z.1.2.2.2.1.1.2.2.1) (by decide))
  have hi : Wall 418 247 138 := advance (b := 417) (by decide) (by decide) (w417 z).2.1 (by decide) (seed (h := 445) (Profile.pathBad 0 [554, 552] (by decide +kernel)) (by decide))
  exact extend (b := 417) (w417 z).2.2 lo hi (by decide)

theorem w419 (z : Premises) : Frame 419 247 144 137 := by
  have lo : Wall 419 247 144 := carry (b := 418) (D := 246) (by decide) (by decide) (by decide) (w418 z).1
  have hi : Wall 419 248 137 := advance (b := 418) (by decide) (by decide) (weaken (E := 248) (w418 z).2.1 (by decide)) (by decide) (seed (h := 443) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 418) (w418 z).2.2 lo hi (by decide)

theorem w420 (z : Premises) : Frame 420 248 137 136 := by
  have lo : Wall 420 248 137 := advance (b := 419) (by decide) (by decide) (w419 z).2.1 (by decide) (seed (h := 444) (z.1.2.2.2.1.1.2.2.2) (by decide))
  have hi : Wall 420 249 136 := advance (b := 419) (by decide) (by decide) (weaken (E := 249) (w419 z).2.1 (by decide)) (by decide) (seed (h := 441) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 419) (w419 z).2.2 lo hi (by decide)

theorem w421 (z : Premises) : Frame 421 248 141 135 := by
  have lo : Wall 421 248 141 := advance (b := 420) (by decide) (by decide) (w420 z).1 (by decide) (seed (h := 453) (z.1.2.2.2.1.2.1.1) (by decide))
  have hi : Wall 421 249 135 := advance (b := 420) (by decide) (by decide) (w420 z).2.1 (by decide) (seed (h := 440) (Profile.pathBad 0 [554] (by decide +kernel)) (by decide))
  exact extend (b := 420) (w420 z).2.2 lo hi (by decide)

theorem w422 (z : Premises) : Frame 422 249 141 134 := by
  have lo : Wall 422 249 141 := carry (b := 421) (D := 248) (by decide) (by decide) (by decide) (w421 z).1
  have hi : Wall 422 250 134 := advance (b := 421) (by decide) (by decide) (weaken (E := 250) (w421 z).2.1 (by decide)) (by decide) (seed (h := 438) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 421) (w421 z).2.2 lo hi (by decide)

theorem w423 (z : Premises) : Frame 423 249 145 137 := by
  have lo : Wall 423 249 145 := advance (b := 422) (by decide) (by decide) (w422 z).1 (by decide) (seed (h := 462) (z.1.2.2.2.1.2.1.2.1) (by decide))
  have hi : Wall 423 250 137 := advance (b := 422) (by decide) (by decide) (w422 z).2.1 (by decide) (seed (h := 445) (Profile.pathBad 0 [558] (by decide +kernel)) (by decide))
  exact extend (b := 422) (w422 z).2.2 lo hi (by decide)

theorem w424 (z : Premises) : Frame 424 250 145 136 := by
  have lo : Wall 424 250 145 := carry (b := 423) (D := 249) (by decide) (by decide) (by decide) (w423 z).1
  have hi : Wall 424 251 136 := advance (b := 423) (by decide) (by decide) (weaken (E := 251) (w423 z).2.1 (by decide)) (by decide) (seed (h := 443) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 423) (w423 z).2.2 lo hi (by decide)

theorem w425 (z : Premises) : Frame 425 250 149 145 := by
  have lo : Wall 425 250 149 := advance (b := 424) (by decide) (by decide) (w424 z).1 (by decide) (seed (h := 471) (z.1.2.2.2.1.2.1.2.2) (by decide))
  have hi : Wall 425 251 145 := carry (b := 424) (D := 250) (by decide) (by decide) (by decide) (w424 z).1
  exact extend (b := 424) (w424 z).2.2 lo hi (by decide)

theorem w426 (z : Premises) : Frame 426 251 144 144 := by
  have lo : Wall 426 251 144 := advance (b := 425) (by decide) (by decide) (w425 z).2.1 (by decide) (seed (h := 461) (z.1.2.2.2.1.2.2.1) (by decide))
  have hi : Wall 426 252 144 := weaken lo (by decide)
  exact extend (b := 425) (w425 z).2.2 lo hi (by decide)

theorem w427 (z : Premises) : Frame 427 252 144 143 := by
  have lo : Wall 427 252 144 := carry (b := 426) (D := 251) (by decide) (by decide) (by decide) (w426 z).1
  have hi : Wall 427 253 143 := advance (b := 426) (by decide) (by decide) (weaken (E := 253) (w426 z).2.1 (by decide)) (by decide) (seed (h := 458) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 426) (w426 z).2.2 lo hi (by decide)

theorem w428 (z : Premises) : Frame 428 252 145 142 := by
  have lo : Wall 428 252 145 := advance (b := 427) (by decide) (by decide) (w427 z).1 (by decide) (seed (h := 464) (z.1.2.2.2.1.2.2.2.1) (by decide))
  have hi : Wall 428 253 142 := advance (b := 427) (by decide) (by decide) (w427 z).2.1 (by decide) (seed (h := 457) (Profile.pathBad 0 [568] (by decide +kernel)) (by decide))
  exact extend (b := 427) (w427 z).2.2 lo hi (by decide)

theorem w429 (z : Premises) : Frame 429 253 145 141 := by
  have lo : Wall 429 253 145 := carry (b := 428) (D := 252) (by decide) (by decide) (by decide) (w428 z).1
  have hi : Wall 429 254 141 := advance (b := 428) (by decide) (by decide) (weaken (E := 254) (w428 z).2.1 (by decide)) (by decide) (seed (h := 455) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 428) (w428 z).2.2 lo hi (by decide)

theorem w430 (z : Premises) : Frame 430 253 148 145 := by
  have lo : Wall 430 253 148 := advance (b := 429) (by decide) (by decide) (w429 z).1 (by decide) (seed (h := 471) (z.1.2.2.2.1.2.2.2.2) (by decide))
  have hi : Wall 430 254 145 := carry (b := 429) (D := 253) (by decide) (by decide) (by decide) (w429 z).1
  exact extend (b := 429) (w429 z).2.2 lo hi (by decide)

theorem w431 (z : Premises) : Frame 431 254 144 144 := by
  have lo : Wall 431 254 144 := advance (b := 430) (by decide) (by decide) (w430 z).2.1 (by decide) (seed (h := 463) (z.1.2.2.2.2.1.1.1) (by decide))
  have hi : Wall 431 255 144 := weaken lo (by decide)
  exact extend (b := 430) (w430 z).2.2 lo hi (by decide)

theorem w432 (z : Premises) : Frame 432 255 144 143 := by
  have lo : Wall 432 255 144 := carry (b := 431) (D := 254) (by decide) (by decide) (by decide) (w431 z).1
  have hi : Wall 432 256 143 := advance (b := 431) (by decide) (by decide) (weaken (E := 256) (w431 z).2.1 (by decide)) (by decide) (seed (h := 460) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 431) (w431 z).2.2 lo hi (by decide)

theorem w433 (z : Premises) : Frame 433 255 146 142 := by
  have lo : Wall 433 255 146 := advance (b := 432) (by decide) (by decide) (w432 z).1 (by decide) (seed (h := 468) (z.1.2.2.2.2.1.1.2) (by decide))
  have hi : Wall 433 256 142 := advance (b := 432) (by decide) (by decide) (w432 z).2.1 (by decide) (seed (h := 459) (Profile.pathBad 0 [573] (by decide +kernel)) (by decide))
  exact extend (b := 432) (w432 z).2.2 lo hi (by decide)

theorem w434 (z : Premises) : Frame 434 256 146 141 := by
  have lo : Wall 434 256 146 := carry (b := 433) (D := 255) (by decide) (by decide) (by decide) (w433 z).1
  have hi : Wall 434 257 141 := advance (b := 433) (by decide) (by decide) (weaken (E := 257) (w433 z).2.1 (by decide)) (by decide) (seed (h := 457) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 433) (w433 z).2.2 lo hi (by decide)

theorem w435 (z : Premises) : Frame 435 256 150 142 := by
  have lo : Wall 435 256 150 := advance (b := 434) (by decide) (by decide) (w434 z).1 (by decide) (seed (h := 477) (z.1.2.2.2.2.1.2.1) (by decide))
  have hi : Wall 435 257 142 := advance (b := 434) (by decide) (by decide) (w434 z).2.1 (by decide) (seed (h := 460) (Profile.pathBad 0 [575, 573] (by decide +kernel)) (by decide))
  exact extend (b := 434) (w434 z).2.2 lo hi (by decide)

theorem w436 (z : Premises) : Frame 436 257 150 141 := by
  have lo : Wall 436 257 150 := carry (b := 435) (D := 256) (by decide) (by decide) (by decide) (w435 z).1
  have hi : Wall 436 258 141 := advance (b := 435) (by decide) (by decide) (weaken (E := 258) (w435 z).2.1 (by decide)) (by decide) (seed (h := 458) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 435) (w435 z).2.2 lo hi (by decide)

theorem w437 (z : Premises) : Frame 437 258 150 140 := by
  have lo : Wall 437 258 150 := carry (b := 436) (D := 257) (by decide) (by decide) (by decide) (w436 z).1
  have hi : Wall 437 259 140 := advance (b := 436) (by decide) (by decide) (weaken (E := 259) (w436 z).2.1 (by decide)) (by decide) (seed (h := 456) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 436) (w436 z).2.2 lo hi (by decide)

theorem w438 (z : Premises) : Frame 438 258 149 139 := by
  have lo : Wall 438 258 149 := advance (b := 437) (by decide) (by decide) (w437 z).1 (by decide) (seed (h := 476) (z.1.2.2.2.2.1.2.2.1) (by decide))
  have hi : Wall 438 259 139 := advance (b := 437) (by decide) (by decide) (w437 z).2.1 (by decide) (seed (h := 455) (Profile.pathBad 0 [575] (by decide +kernel)) (by decide))
  exact extend (b := 437) (w437 z).2.2 lo hi (by decide)

theorem w439 (z : Premises) : Frame 439 259 149 138 := by
  have lo : Wall 439 259 149 := carry (b := 438) (D := 258) (by decide) (by decide) (by decide) (w438 z).1
  have hi : Wall 439 260 138 := advance (b := 438) (by decide) (by decide) (weaken (E := 260) (w438 z).2.1 (by decide)) (by decide) (seed (h := 453) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 438) (w438 z).2.2 lo hi (by decide)

theorem w440 (z : Premises) : Frame 440 259 149 142 := by
  have lo : Wall 440 259 149 := advance (b := 439) (by decide) (by decide) (w439 z).1 (by decide) (seed (h := 477) (z.1.2.2.2.2.1.2.2.2) (by decide))
  have hi : Wall 440 260 142 := advance (b := 439) (by decide) (by decide) (w439 z).2.1 (by decide) (seed (h := 462) (Profile.pathBad 0 [580] (by decide +kernel)) (by decide))
  exact extend (b := 439) (w439 z).2.2 lo hi (by decide)

theorem w441 (z : Premises) : Frame 441 260 149 141 := by
  have lo : Wall 441 260 149 := carry (b := 440) (D := 259) (by decide) (by decide) (by decide) (w440 z).1
  have hi : Wall 441 261 141 := advance (b := 440) (by decide) (by decide) (weaken (E := 261) (w440 z).2.1 (by decide)) (by decide) (seed (h := 460) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 440) (w440 z).2.2 lo hi (by decide)

theorem w442 (z : Premises) : Frame 442 260 154 149 := by
  have lo : Wall 442 260 154 := advance (b := 441) (by decide) (by decide) (w441 z).1 (by decide) (seed (h := 488) (z.1.2.2.2.2.2.1.1) (by decide))
  have hi : Wall 442 261 149 := carry (b := 441) (D := 260) (by decide) (by decide) (by decide) (w441 z).1
  exact extend (b := 441) (w441 z).2.2 lo hi (by decide)

theorem w443 (z : Premises) : Frame 443 261 148 148 := by
  have lo : Wall 443 261 148 := advance (b := 442) (by decide) (by decide) (w442 z).2.1 (by decide) (seed (h := 476) (z.1.2.2.2.2.2.1.2.1) (by decide))
  have hi : Wall 443 262 148 := weaken lo (by decide)
  exact extend (b := 442) (w442 z).2.2 lo hi (by decide)

theorem w444 (z : Premises) : Frame 444 262 148 147 := by
  have lo : Wall 444 262 148 := carry (b := 443) (D := 261) (by decide) (by decide) (by decide) (w443 z).1
  have hi : Wall 444 263 147 := advance (b := 443) (by decide) (by decide) (weaken (E := 263) (w443 z).2.1 (by decide)) (by decide) (seed (h := 473) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 443) (w443 z).2.2 lo hi (by decide)

theorem w445 (z : Premises) : Frame 445 262 150 146 := by
  have lo : Wall 445 262 150 := advance (b := 444) (by decide) (by decide) (w444 z).1 (by decide) (seed (h := 481) (z.1.2.2.2.2.2.1.2.2) (by decide))
  have hi : Wall 445 263 146 := advance (b := 444) (by decide) (by decide) (w444 z).2.1 (by decide) (seed (h := 472) (Profile.pathBad 0 [589] (by decide +kernel)) (by decide))
  exact extend (b := 444) (w444 z).2.2 lo hi (by decide)

theorem w446 (z : Premises) : Frame 446 263 150 145 := by
  have lo : Wall 446 263 150 := carry (b := 445) (D := 262) (by decide) (by decide) (by decide) (w445 z).1
  have hi : Wall 446 264 145 := advance (b := 445) (by decide) (by decide) (weaken (E := 264) (w445 z).2.1 (by decide)) (by decide) (seed (h := 470) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 445) (w445 z).2.2 lo hi (by decide)

theorem w447 (z : Premises) : Frame 447 263 153 149 := by
  have lo : Wall 447 263 153 := advance (b := 446) (by decide) (by decide) (w446 z).1 (by decide) (seed (h := 488) (z.1.2.2.2.2.2.2.1) (by decide))
  have hi : Wall 447 264 149 := advance (b := 446) (by decide) (by decide) (w446 z).2.1 (by decide) (seed (h := 479) (Profile.pathBad 0 [594, 592] (by decide +kernel)) (by decide))
  exact extend (b := 446) (w446 z).2.2 lo hi (by decide)

theorem w448 (z : Premises) : Frame 448 264 153 148 := by
  have lo : Wall 448 264 153 := carry (b := 447) (D := 263) (by decide) (by decide) (by decide) (w447 z).1
  have hi : Wall 448 265 148 := advance (b := 447) (by decide) (by decide) (weaken (E := 265) (w447 z).2.1 (by decide)) (by decide) (seed (h := 477) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 447) (w447 z).2.2 lo hi (by decide)

theorem w449 (z : Premises) : Frame 449 265 148 147 := by
  have lo : Wall 449 265 148 := advance (b := 448) (by decide) (by decide) (w448 z).2.1 (by decide) (seed (h := 478) (z.1.2.2.2.2.2.2.2.1) (by decide))
  have hi : Wall 449 266 147 := advance (b := 448) (by decide) (by decide) (weaken (E := 266) (w448 z).2.1 (by decide)) (by decide) (seed (h := 475) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 448) (w448 z).2.2 lo hi (by decide)

theorem w450 (z : Premises) : Frame 450 265 151 146 := by
  have lo : Wall 450 265 151 := advance (b := 449) (by decide) (by decide) (w449 z).1 (by decide) (seed (h := 485) (z.1.2.2.2.2.2.2.2.2) (by decide))
  have hi : Wall 450 266 146 := advance (b := 449) (by decide) (by decide) (w449 z).2.1 (by decide) (seed (h := 474) (Profile.pathBad 0 [594] (by decide +kernel)) (by decide))
  exact extend (b := 449) (w449 z).2.2 lo hi (by decide)

theorem w451 (z : Premises) : Frame 451 266 151 145 := by
  have lo : Wall 451 266 151 := carry (b := 450) (D := 265) (by decide) (by decide) (by decide) (w450 z).1
  have hi : Wall 451 267 145 := advance (b := 450) (by decide) (by decide) (weaken (E := 267) (w450 z).2.1 (by decide)) (by decide) (seed (h := 472) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 450) (w450 z).2.2 lo hi (by decide)

theorem w452 (z : Premises) : Frame 452 266 153 147 := by
  have lo : Wall 452 266 153 := advance (b := 451) (by decide) (by decide) (w451 z).1 (by decide) (seed (h := 490) (z.2.1.1.1.1.1.1.1) (by decide))
  have hi : Wall 452 267 147 := advance (b := 451) (by decide) (by decide) (w451 z).2.1 (by decide) (seed (h := 477) (Profile.pathBad 0 [597] (by decide +kernel)) (by decide))
  exact extend (b := 451) (w451 z).2.2 lo hi (by decide)

theorem w453 (z : Premises) : Frame 453 267 153 146 := by
  have lo : Wall 453 267 153 := carry (b := 452) (D := 266) (by decide) (by decide) (by decide) (w452 z).1
  have hi : Wall 453 268 146 := advance (b := 452) (by decide) (by decide) (weaken (E := 268) (w452 z).2.1 (by decide)) (by decide) (seed (h := 475) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 452) (w452 z).2.2 lo hi (by decide)

theorem w454 (z : Premises) : Frame 454 268 153 145 := by
  have lo : Wall 454 268 153 := carry (b := 453) (D := 267) (by decide) (by decide) (by decide) (w453 z).1
  have hi : Wall 454 269 145 := advance (b := 453) (by decide) (by decide) (weaken (E := 269) (w453 z).2.1 (by decide)) (by decide) (seed (h := 473) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 453) (w453 z).2.2 lo hi (by decide)

theorem w455 (z : Premises) : Frame 455 268 153 144 := by
  have lo : Wall 455 268 153 := advance (b := 454) (by decide) (by decide) (w454 z).1 (by decide) (seed (h := 491) (z.2.1.1.1.1.1.1.2) (by decide))
  have hi : Wall 455 269 144 := advance (b := 454) (by decide) (by decide) (w454 z).2.1 (by decide) (seed (h := 472) (Profile.pathBad 0 [597] (by decide +kernel)) (by decide))
  exact extend (b := 454) (w454 z).2.2 lo hi (by decide)

theorem w456 (z : Premises) : Frame 456 269 153 143 := by
  have lo : Wall 456 269 153 := carry (b := 455) (D := 268) (by decide) (by decide) (by decide) (w455 z).1
  have hi : Wall 456 270 143 := advance (b := 455) (by decide) (by decide) (weaken (E := 270) (w455 z).2.1 (by decide)) (by decide) (seed (h := 470) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 455) (w455 z).2.2 lo hi (by decide)

theorem w457 (z : Premises) : Frame 457 269 154 147 := by
  have lo : Wall 457 269 154 := advance (b := 456) (by decide) (by decide) (w456 z).1 (by decide) (seed (h := 494) (z.2.1.1.1.1.1.2.1) (by decide))
  have hi : Wall 457 270 147 := advance (b := 456) (by decide) (by decide) (w456 z).2.1 (by decide) (seed (h := 479) (Profile.pathBad 0 [602] (by decide +kernel)) (by decide))
  exact extend (b := 456) (w456 z).2.2 lo hi (by decide)

theorem w458 (z : Premises) : Frame 458 270 154 146 := by
  have lo : Wall 458 270 154 := carry (b := 457) (D := 269) (by decide) (by decide) (by decide) (w457 z).1
  have hi : Wall 458 271 146 := advance (b := 457) (by decide) (by decide) (weaken (E := 271) (w457 z).2.1 (by decide)) (by decide) (seed (h := 477) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 457) (w457 z).2.2 lo hi (by decide)

theorem w459 (z : Premises) : Frame 459 270 160 154 := by
  have lo : Wall 459 270 160 := advance (b := 458) (by decide) (by decide) (w458 z).1 (by decide) (seed (h := 507) (z.2.1.1.1.1.1.2.2.1) (by decide))
  have hi : Wall 459 271 154 := carry (b := 458) (D := 270) (by decide) (by decide) (by decide) (w458 z).1
  exact extend (b := 458) (w458 z).2.2 lo hi (by decide)

theorem w460 (z : Premises) : Frame 460 271 153 153 := by
  have lo : Wall 460 271 153 := advance (b := 459) (by decide) (by decide) (w459 z).2.1 (by decide) (seed (h := 493) (z.2.1.1.1.1.1.2.2.2) (by decide))
  have hi : Wall 460 272 153 := weaken lo (by decide)
  exact extend (b := 459) (w459 z).2.2 lo hi (by decide)

theorem w461 (z : Premises) : Frame 461 272 153 152 := by
  have lo : Wall 461 272 153 := carry (b := 460) (D := 271) (by decide) (by decide) (by decide) (w460 z).1
  have hi : Wall 461 273 152 := advance (b := 460) (by decide) (by decide) (weaken (E := 273) (w460 z).2.1 (by decide)) (by decide) (seed (h := 490) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 460) (w460 z).2.2 lo hi (by decide)

theorem w462 (z : Premises) : Frame 462 272 155 151 := by
  have lo : Wall 462 272 155 := advance (b := 461) (by decide) (by decide) (w461 z).1 (by decide) (seed (h := 498) (z.2.1.1.1.1.2.1.1) (by decide))
  have hi : Wall 462 273 151 := advance (b := 461) (by decide) (by decide) (w461 z).2.1 (by decide) (seed (h := 489) (Profile.pathBad 0 [611] (by decide +kernel)) (by decide))
  exact extend (b := 461) (w461 z).2.2 lo hi (by decide)

theorem w463 (z : Premises) : Frame 463 273 155 150 := by
  have lo : Wall 463 273 155 := carry (b := 462) (D := 272) (by decide) (by decide) (by decide) (w462 z).1
  have hi : Wall 463 274 150 := advance (b := 462) (by decide) (by decide) (weaken (E := 274) (w462 z).2.1 (by decide)) (by decide) (seed (h := 487) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 462) (w462 z).2.2 lo hi (by decide)

theorem w464 (z : Premises) : Frame 464 273 159 152 := by
  have lo : Wall 464 273 159 := advance (b := 463) (by decide) (by decide) (w463 z).1 (by decide) (seed (h := 507) (z.2.1.1.1.1.2.1.2) (by decide))
  have hi : Wall 464 274 152 := advance (b := 463) (by decide) (by decide) (w463 z).2.1 (by decide) (seed (h := 492) (Profile.pathBad 0 [614, 612] (by decide +kernel)) (by decide))
  exact extend (b := 463) (w463 z).2.2 lo hi (by decide)

theorem w465 (z : Premises) : Frame 465 274 159 151 := by
  have lo : Wall 465 274 159 := carry (b := 464) (D := 273) (by decide) (by decide) (by decide) (w464 z).1
  have hi : Wall 465 275 151 := advance (b := 464) (by decide) (by decide) (weaken (E := 275) (w464 z).2.1 (by decide)) (by decide) (seed (h := 490) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 464) (w464 z).2.2 lo hi (by decide)

theorem w466 (z : Premises) : Frame 466 275 159 150 := by
  have lo : Wall 466 275 159 := carry (b := 465) (D := 274) (by decide) (by decide) (by decide) (w465 z).1
  have hi : Wall 466 276 150 := advance (b := 465) (by decide) (by decide) (weaken (E := 276) (w465 z).2.1 (by decide)) (by decide) (seed (h := 488) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 465) (w465 z).2.2 lo hi (by decide)

theorem w467 (z : Premises) : Frame 467 275 159 149 := by
  have lo : Wall 467 275 159 := advance (b := 466) (by decide) (by decide) (w466 z).1 (by decide) (seed (h := 508) (z.2.1.1.1.1.2.2.1) (by decide))
  have hi : Wall 467 276 149 := advance (b := 466) (by decide) (by decide) (w466 z).2.1 (by decide) (seed (h := 487) (Profile.pathBad 0 [614] (by decide +kernel)) (by decide))
  exact extend (b := 466) (w466 z).2.2 lo hi (by decide)

theorem w468 (z : Premises) : Frame 468 276 159 148 := by
  have lo : Wall 468 276 159 := carry (b := 467) (D := 275) (by decide) (by decide) (by decide) (w467 z).1
  have hi : Wall 468 277 148 := advance (b := 467) (by decide) (by decide) (weaken (E := 277) (w467 z).2.1 (by decide)) (by decide) (seed (h := 485) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 467) (w467 z).2.2 lo hi (by decide)

theorem w469 (z : Premises) : Frame 469 276 159 152 := by
  have lo : Wall 469 276 159 := advance (b := 468) (by decide) (by decide) (w468 z).1 (by decide) (seed (h := 509) (z.2.1.1.1.1.2.2.2.1) (by decide))
  have hi : Wall 469 277 152 := advance (b := 468) (by decide) (by decide) (w468 z).2.1 (by decide) (seed (h := 494) (Profile.pathBad 0 [619] (by decide +kernel)) (by decide))
  exact extend (b := 468) (w468 z).2.2 lo hi (by decide)

theorem w470 (z : Premises) : Frame 470 277 159 151 := by
  have lo : Wall 470 277 159 := carry (b := 469) (D := 276) (by decide) (by decide) (by decide) (w469 z).1
  have hi : Wall 470 278 151 := advance (b := 469) (by decide) (by decide) (weaken (E := 278) (w469 z).2.1 (by decide)) (by decide) (seed (h := 492) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 469) (w469 z).2.2 lo hi (by decide)

theorem w471 (z : Premises) : Frame 471 278 159 150 := by
  have lo : Wall 471 278 159 := carry (b := 470) (D := 277) (by decide) (by decide) (by decide) (w470 z).1
  have hi : Wall 471 279 150 := advance (b := 470) (by decide) (by decide) (weaken (E := 279) (w470 z).2.1 (by decide)) (by decide) (seed (h := 490) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 470) (w470 z).2.2 lo hi (by decide)

theorem w472 (z : Premises) : Frame 472 278 158 149 := by
  have lo : Wall 472 278 158 := advance (b := 471) (by decide) (by decide) (w471 z).1 (by decide) (seed (h := 508) (z.2.1.1.1.1.2.2.2.2) (by decide))
  have hi : Wall 472 279 149 := advance (b := 471) (by decide) (by decide) (w471 z).2.1 (by decide) (seed (h := 489) (Profile.pathBad 0 [619] (by decide +kernel)) (by decide))
  exact extend (b := 471) (w471 z).2.2 lo hi (by decide)

theorem w473 (z : Premises) : Frame 473 279 158 148 := by
  have lo : Wall 473 279 158 := carry (b := 472) (D := 278) (by decide) (by decide) (by decide) (w472 z).1
  have hi : Wall 473 280 148 := advance (b := 472) (by decide) (by decide) (weaken (E := 280) (w472 z).2.1 (by decide)) (by decide) (seed (h := 487) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 472) (w472 z).2.2 lo hi (by decide)

theorem w474 (z : Premises) : Frame 474 279 159 152 := by
  have lo : Wall 474 279 159 := advance (b := 473) (by decide) (by decide) (w473 z).1 (by decide) (seed (h := 511) (z.2.1.1.1.2.1.1.1) (by decide))
  have hi : Wall 474 280 152 := advance (b := 473) (by decide) (by decide) (w473 z).2.1 (by decide) (seed (h := 496) (Profile.pathBad 0 [624] (by decide +kernel)) (by decide))
  exact extend (b := 473) (w473 z).2.2 lo hi (by decide)

theorem w475 (z : Premises) : Frame 475 280 159 151 := by
  have lo : Wall 475 280 159 := carry (b := 474) (D := 279) (by decide) (by decide) (by decide) (w474 z).1
  have hi : Wall 475 281 151 := advance (b := 474) (by decide) (by decide) (weaken (E := 281) (w474 z).2.1 (by decide)) (by decide) (seed (h := 494) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 474) (w474 z).2.2 lo hi (by decide)

theorem w476 (z : Premises) : Frame 476 280 163 159 := by
  have lo : Wall 476 280 163 := advance (b := 475) (by decide) (by decide) (w475 z).1 (by decide) (seed (h := 520) (z.2.1.1.1.2.1.1.2) (by decide))
  have hi : Wall 476 281 159 := carry (b := 475) (D := 280) (by decide) (by decide) (by decide) (w475 z).1
  exact extend (b := 475) (w475 z).2.2 lo hi (by decide)

theorem w477 (z : Premises) : Frame 477 281 163 158 := by
  have lo : Wall 477 281 163 := carry (b := 476) (D := 280) (by decide) (by decide) (by decide) (w476 z).1
  have hi : Wall 477 282 158 := advance (b := 476) (by decide) (by decide) (weaken (E := 282) (w476 z).2.1 (by decide)) (by decide) (seed (h := 509) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 476) (w476 z).2.2 lo hi (by decide)

theorem w478 (z : Premises) : Frame 478 282 158 157 := by
  have lo : Wall 478 282 158 := advance (b := 477) (by decide) (by decide) (w477 z).2.1 (by decide) (seed (h := 510) (z.2.1.1.1.2.1.2.1) (by decide))
  have hi : Wall 478 283 157 := advance (b := 477) (by decide) (by decide) (weaken (E := 283) (w477 z).2.1 (by decide)) (by decide) (seed (h := 507) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 477) (w477 z).2.2 lo hi (by decide)

theorem w479 (z : Premises) : Frame 479 282 161 156 := by
  have lo : Wall 479 282 161 := advance (b := 478) (by decide) (by decide) (w478 z).1 (by decide) (seed (h := 517) (z.2.1.1.1.2.1.2.2.1) (by decide))
  have hi : Wall 479 283 156 := advance (b := 478) (by decide) (by decide) (w478 z).2.1 (by decide) (seed (h := 506) (Profile.pathBad 0 [633] (by decide +kernel)) (by decide))
  exact extend (b := 478) (w478 z).2.2 lo hi (by decide)

theorem w480 (z : Premises) : Frame 480 283 161 155 := by
  have lo : Wall 480 283 161 := carry (b := 479) (D := 282) (by decide) (by decide) (by decide) (w479 z).1
  have hi : Wall 480 284 155 := advance (b := 479) (by decide) (by decide) (weaken (E := 284) (w479 z).2.1 (by decide)) (by decide) (seed (h := 504) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 479) (w479 z).2.2 lo hi (by decide)

theorem w481 (z : Premises) : Frame 481 283 165 157 := by
  have lo : Wall 481 283 165 := advance (b := 480) (by decide) (by decide) (w480 z).1 (by decide) (seed (h := 526) (z.2.1.1.1.2.1.2.2.2) (by decide))
  have hi : Wall 481 284 157 := advance (b := 480) (by decide) (by decide) (w480 z).2.1 (by decide) (seed (h := 509) (Profile.pathBad 0 [636] (by decide +kernel)) (by decide))
  exact extend (b := 480) (w480 z).2.2 lo hi (by decide)

theorem w482 (z : Premises) : Frame 482 284 165 156 := by
  have lo : Wall 482 284 165 := carry (b := 481) (D := 283) (by decide) (by decide) (by decide) (w481 z).1
  have hi : Wall 482 285 156 := advance (b := 481) (by decide) (by decide) (weaken (E := 285) (w481 z).2.1 (by decide)) (by decide) (seed (h := 507) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 481) (w481 z).2.2 lo hi (by decide)

theorem w483 (z : Premises) : Frame 483 285 157 155 := by
  have lo : Wall 483 285 157 := advance (b := 482) (by decide) (by decide) (w482 z).2.1 (by decide) (seed (h := 510) (z.2.1.1.1.2.2.1.1) (by decide))
  have hi : Wall 483 286 155 := advance (b := 482) (by decide) (by decide) (weaken (E := 286) (w482 z).2.1 (by decide)) (by decide) (seed (h := 505) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 482) (w482 z).2.2 lo hi (by decide)

theorem w484 (z : Premises) : Frame 484 285 163 154 := by
  have lo : Wall 484 285 163 := advance (b := 483) (by decide) (by decide) (w483 z).1 (by decide) (seed (h := 523) (z.2.1.1.1.2.2.1.2.1) (by decide))
  have hi : Wall 484 286 154 := advance (b := 483) (by decide) (by decide) (w483 z).2.1 (by decide) (seed (h := 504) (Profile.pathBad 0 [636] (by decide +kernel)) (by decide))
  exact extend (b := 483) (w483 z).2.2 lo hi (by decide)

theorem w485 (z : Premises) : Frame 485 286 163 153 := by
  have lo : Wall 485 286 163 := carry (b := 484) (D := 285) (by decide) (by decide) (by decide) (w484 z).1
  have hi : Wall 485 287 153 := advance (b := 484) (by decide) (by decide) (weaken (E := 287) (w484 z).2.1 (by decide)) (by decide) (seed (h := 502) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 484) (w484 z).2.2 lo hi (by decide)

theorem w486 (z : Premises) : Frame 486 286 164 157 := by
  have lo : Wall 486 286 164 := advance (b := 485) (by decide) (by decide) (w485 z).1 (by decide) (seed (h := 526) (z.2.1.1.1.2.2.1.2.2) (by decide))
  have hi : Wall 486 287 157 := advance (b := 485) (by decide) (by decide) (w485 z).2.1 (by decide) (seed (h := 511) (Profile.pathBad 0 [641] (by decide +kernel)) (by decide))
  exact extend (b := 485) (w485 z).2.2 lo hi (by decide)

theorem w487 (z : Premises) : Frame 487 287 164 156 := by
  have lo : Wall 487 287 164 := carry (b := 486) (D := 286) (by decide) (by decide) (by decide) (w486 z).1
  have hi : Wall 487 288 156 := advance (b := 486) (by decide) (by decide) (weaken (E := 288) (w486 z).2.1 (by decide)) (by decide) (seed (h := 509) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 486) (w486 z).2.2 lo hi (by decide)

theorem w488 (z : Premises) : Frame 488 288 164 155 := by
  have lo : Wall 488 288 164 := carry (b := 487) (D := 287) (by decide) (by decide) (by decide) (w487 z).1
  have hi : Wall 488 289 155 := advance (b := 487) (by decide) (by decide) (weaken (E := 289) (w487 z).2.1 (by decide)) (by decide) (seed (h := 507) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 487) (w487 z).2.2 lo hi (by decide)

theorem w489 (z : Premises) : Frame 489 288 164 154 := by
  have lo : Wall 489 288 164 := advance (b := 488) (by decide) (by decide) (w488 z).1 (by decide) (seed (h := 527) (z.2.1.1.1.2.2.2.1) (by decide))
  have hi : Wall 489 289 154 := advance (b := 488) (by decide) (by decide) (w488 z).2.1 (by decide) (seed (h := 506) (Profile.pathBad 0 [641] (by decide +kernel)) (by decide))
  exact extend (b := 488) (w488 z).2.2 lo hi (by decide)

theorem w490 (z : Premises) : Frame 490 289 164 153 := by
  have lo : Wall 490 289 164 := carry (b := 489) (D := 288) (by decide) (by decide) (by decide) (w489 z).1
  have hi : Wall 490 290 153 := advance (b := 489) (by decide) (by decide) (weaken (E := 290) (w489 z).2.1 (by decide)) (by decide) (seed (h := 504) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 489) (w489 z).2.2 lo hi (by decide)

theorem w491 (z : Premises) : Frame 491 289 164 157 := by
  have lo : Wall 491 289 164 := advance (b := 490) (by decide) (by decide) (w490 z).1 (by decide) (seed (h := 528) (z.2.1.1.1.2.2.2.2.1) (by decide))
  have hi : Wall 491 290 157 := advance (b := 490) (by decide) (by decide) (w490 z).2.1 (by decide) (seed (h := 513) (Profile.pathBad 0 [646] (by decide +kernel)) (by decide))
  exact extend (b := 490) (w490 z).2.2 lo hi (by decide)

theorem w492 (z : Premises) : Frame 492 290 164 156 := by
  have lo : Wall 492 290 164 := carry (b := 491) (D := 289) (by decide) (by decide) (by decide) (w491 z).1
  have hi : Wall 492 291 156 := advance (b := 491) (by decide) (by decide) (weaken (E := 291) (w491 z).2.1 (by decide)) (by decide) (seed (h := 511) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 491) (w491 z).2.2 lo hi (by decide)

theorem w493 (z : Premises) : Frame 493 290 167 162 := by
  have lo : Wall 493 290 167 := advance (b := 492) (by decide) (by decide) (w492 z).1 (by decide) (seed (h := 535) (z.2.1.1.1.2.2.2.2.2) (by decide))
  have hi : Wall 493 291 162 := advance (b := 492) (by decide) (by decide) (w492 z).2.1 (by decide) (seed (h := 524) (Profile.pathBad 0 [653, 651] (by decide +kernel)) (by decide))
  exact extend (b := 492) (w492 z).2.2 lo hi (by decide)

theorem w494 (z : Premises) : Frame 494 291 167 161 := by
  have lo : Wall 494 291 167 := carry (b := 493) (D := 290) (by decide) (by decide) (by decide) (w493 z).1
  have hi : Wall 494 292 161 := advance (b := 493) (by decide) (by decide) (weaken (E := 292) (w493 z).2.1 (by decide)) (by decide) (seed (h := 522) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 493) (w493 z).2.2 lo hi (by decide)

theorem w495 (z : Premises) : Frame 495 292 167 160 := by
  have lo : Wall 495 292 167 := carry (b := 494) (D := 291) (by decide) (by decide) (by decide) (w494 z).1
  have hi : Wall 495 293 160 := advance (b := 494) (by decide) (by decide) (weaken (E := 293) (w494 z).2.1 (by decide)) (by decide) (seed (h := 520) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 494) (w494 z).2.2 lo hi (by decide)

theorem w496 (z : Premises) : Frame 496 292 168 159 := by
  have lo : Wall 496 292 168 := advance (b := 495) (by decide) (by decide) (w495 z).1 (by decide) (seed (h := 538) (z.2.1.1.2.1.1.1.1) (by decide))
  have hi : Wall 496 293 159 := advance (b := 495) (by decide) (by decide) (w495 z).2.1 (by decide) (seed (h := 519) (Profile.pathBad 0 [653] (by decide +kernel)) (by decide))
  exact extend (b := 495) (w495 z).2.2 lo hi (by decide)

theorem w497 (z : Premises) : Frame 497 293 168 158 := by
  have lo : Wall 497 293 168 := carry (b := 496) (D := 292) (by decide) (by decide) (by decide) (w496 z).1
  have hi : Wall 497 294 158 := advance (b := 496) (by decide) (by decide) (weaken (E := 294) (w496 z).2.1 (by decide)) (by decide) (seed (h := 517) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 496) (w496 z).2.2 lo hi (by decide)

theorem w498 (z : Premises) : Frame 498 293 168 161 := by
  have lo : Wall 498 293 168 := advance (b := 497) (by decide) (by decide) (w497 z).1 (by decide) (seed (h := 539) (z.2.1.1.2.1.1.1.2) (by decide))
  have hi : Wall 498 294 161 := advance (b := 497) (by decide) (by decide) (w497 z).2.1 (by decide) (seed (h := 524) (Profile.pathBad 0 [657] (by decide +kernel)) (by decide))
  exact extend (b := 497) (w497 z).2.2 lo hi (by decide)

theorem w499 (z : Premises) : Frame 499 294 168 160 := by
  have lo : Wall 499 294 168 := carry (b := 498) (D := 293) (by decide) (by decide) (by decide) (w498 z).1
  have hi : Wall 499 295 160 := advance (b := 498) (by decide) (by decide) (weaken (E := 295) (w498 z).2.1 (by decide)) (by decide) (seed (h := 522) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 498) (w498 z).2.2 lo hi (by decide)

theorem w500 (z : Premises) : Frame 500 295 168 159 := by
  have lo : Wall 500 295 168 := carry (b := 499) (D := 294) (by decide) (by decide) (by decide) (w499 z).1
  have hi : Wall 500 296 159 := advance (b := 499) (by decide) (by decide) (weaken (E := 296) (w499 z).2.1 (by decide)) (by decide) (seed (h := 520) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 499) (w499 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
