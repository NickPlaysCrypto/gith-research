import Band500
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w501 (z : Premises) : Frame 501 295 168 158 := by
  have lo : Wall 501 295 168 := advance (b := 500) (by decide) (by decide) (w500 z).1 (by decide) (seed (h := 540) (z.2.1.1.2.1.1.2.1) (by decide))
  have hi : Wall 501 296 158 := advance (b := 500) (by decide) (by decide) (w500 z).2.1 (by decide) (seed (h := 519) (Profile.pathBad 0 [657] (by decide +kernel)) (by decide))
  exact extend (b := 500) (w500 z).2.2 lo hi (by decide)

theorem w502 (z : Premises) : Frame 502 296 168 157 := by
  have lo : Wall 502 296 168 := carry (b := 501) (D := 295) (by decide) (by decide) (by decide) (w501 z).1
  have hi : Wall 502 297 157 := advance (b := 501) (by decide) (by decide) (weaken (E := 297) (w501 z).2.1 (by decide)) (by decide) (seed (h := 517) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 501) (w501 z).2.2 lo hi (by decide)

theorem w503 (z : Premises) : Frame 503 296 168 161 := by
  have lo : Wall 503 296 168 := advance (b := 502) (by decide) (by decide) (w502 z).1 (by decide) (seed (h := 541) (z.2.1.1.2.1.1.2.2.1) (by decide))
  have hi : Wall 503 297 161 := advance (b := 502) (by decide) (by decide) (w502 z).2.1 (by decide) (seed (h := 526) (Profile.pathBad 0 [662] (by decide +kernel)) (by decide))
  exact extend (b := 502) (w502 z).2.2 lo hi (by decide)

theorem w504 (z : Premises) : Frame 504 297 168 160 := by
  have lo : Wall 504 297 168 := carry (b := 503) (D := 296) (by decide) (by decide) (by decide) (w503 z).1
  have hi : Wall 504 298 160 := advance (b := 503) (by decide) (by decide) (weaken (E := 298) (w503 z).2.1 (by decide)) (by decide) (seed (h := 524) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 503) (w503 z).2.2 lo hi (by decide)

theorem w505 (z : Premises) : Frame 505 298 168 159 := by
  have lo : Wall 505 298 168 := carry (b := 504) (D := 297) (by decide) (by decide) (by decide) (w504 z).1
  have hi : Wall 505 299 159 := advance (b := 504) (by decide) (by decide) (weaken (E := 299) (w504 z).2.1 (by decide)) (by decide) (seed (h := 522) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 504) (w504 z).2.2 lo hi (by decide)

theorem w506 (z : Premises) : Frame 506 298 169 158 := by
  have lo : Wall 506 298 169 := advance (b := 505) (by decide) (by decide) (w505 z).1 (by decide) (seed (h := 544) (z.2.1.1.2.1.1.2.2.2) (by decide))
  have hi : Wall 506 299 158 := advance (b := 505) (by decide) (by decide) (w505 z).2.1 (by decide) (seed (h := 521) (Profile.pathBad 0 [662] (by decide +kernel)) (by decide))
  exact extend (b := 505) (w505 z).2.2 lo hi (by decide)

theorem w507 (z : Premises) : Frame 507 299 169 157 := by
  have lo : Wall 507 299 169 := carry (b := 506) (D := 298) (by decide) (by decide) (by decide) (w506 z).1
  have hi : Wall 507 300 157 := advance (b := 506) (by decide) (by decide) (weaken (E := 300) (w506 z).2.1 (by decide)) (by decide) (seed (h := 519) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 506) (w506 z).2.2 lo hi (by decide)

theorem w508 (z : Premises) : Frame 508 299 170 162 := by
  have lo : Wall 508 299 170 := advance (b := 507) (by decide) (by decide) (w507 z).1 (by decide) (seed (h := 547) (z.2.1.1.2.1.2.1.1) (by decide))
  have hi : Wall 508 300 162 := advance (b := 507) (by decide) (by decide) (w507 z).2.1 (by decide) (seed (h := 530) (Profile.pathBad 0 [668] (by decide +kernel)) (by decide))
  exact extend (b := 507) (w507 z).2.2 lo hi (by decide)

theorem w509 (z : Premises) : Frame 509 300 170 161 := by
  have lo : Wall 509 300 170 := carry (b := 508) (D := 299) (by decide) (by decide) (by decide) (w508 z).1
  have hi : Wall 509 301 161 := advance (b := 508) (by decide) (by decide) (weaken (E := 301) (w508 z).2.1 (by decide)) (by decide) (seed (h := 528) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 508) (w508 z).2.2 lo hi (by decide)

theorem w510 (z : Premises) : Frame 510 300 173 167 := by
  have lo : Wall 510 300 173 := advance (b := 509) (by decide) (by decide) (w509 z).1 (by decide) (seed (h := 554) (z.2.1.1.2.1.2.1.2.1) (by decide))
  have hi : Wall 510 301 167 := advance (b := 509) (by decide) (by decide) (w509 z).2.1 (by decide) (seed (h := 541) (Profile.pathBad 0 [675] (by decide +kernel)) (by decide))
  exact extend (b := 509) (w509 z).2.2 lo hi (by decide)

theorem w511 (z : Premises) : Frame 511 301 173 166 := by
  have lo : Wall 511 301 173 := carry (b := 510) (D := 300) (by decide) (by decide) (by decide) (w510 z).1
  have hi : Wall 511 302 166 := advance (b := 510) (by decide) (by decide) (weaken (E := 302) (w510 z).2.1 (by decide)) (by decide) (seed (h := 539) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 510) (w510 z).2.2 lo hi (by decide)

theorem w512 (z : Premises) : Frame 512 302 173 165 := by
  have lo : Wall 512 302 173 := carry (b := 511) (D := 301) (by decide) (by decide) (by decide) (w511 z).1
  have hi : Wall 512 303 165 := advance (b := 511) (by decide) (by decide) (weaken (E := 303) (w511 z).2.1 (by decide)) (by decide) (seed (h := 537) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 511) (w511 z).2.2 lo hi (by decide)

theorem w513 (z : Premises) : Frame 513 302 173 164 := by
  have lo : Wall 513 302 173 := advance (b := 512) (by decide) (by decide) (w512 z).1 (by decide) (seed (h := 555) (z.2.1.1.2.1.2.1.2.2) (by decide))
  have hi : Wall 513 303 164 := advance (b := 512) (by decide) (by decide) (w512 z).2.1 (by decide) (seed (h := 536) (Profile.pathBad 0 [675] (by decide +kernel)) (by decide))
  exact extend (b := 512) (w512 z).2.2 lo hi (by decide)

theorem w514 (z : Premises) : Frame 514 303 173 163 := by
  have lo : Wall 514 303 173 := carry (b := 513) (D := 302) (by decide) (by decide) (by decide) (w513 z).1
  have hi : Wall 514 304 163 := advance (b := 513) (by decide) (by decide) (weaken (E := 304) (w513 z).2.1 (by decide)) (by decide) (seed (h := 534) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 513) (w513 z).2.2 lo hi (by decide)

theorem w515 (z : Premises) : Frame 515 303 173 166 := by
  have lo : Wall 515 303 173 := advance (b := 514) (by decide) (by decide) (w514 z).1 (by decide) (seed (h := 556) (z.2.1.1.2.1.2.2.1) (by decide))
  have hi : Wall 515 304 166 := advance (b := 514) (by decide) (by decide) (w514 z).2.1 (by decide) (seed (h := 541) (Profile.pathBad 0 [679] (by decide +kernel)) (by decide))
  exact extend (b := 514) (w514 z).2.2 lo hi (by decide)

theorem w516 (z : Premises) : Frame 516 304 173 165 := by
  have lo : Wall 516 304 173 := carry (b := 515) (D := 303) (by decide) (by decide) (by decide) (w515 z).1
  have hi : Wall 516 305 165 := advance (b := 515) (by decide) (by decide) (weaken (E := 305) (w515 z).2.1 (by decide)) (by decide) (seed (h := 539) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 515) (w515 z).2.2 lo hi (by decide)

theorem w517 (z : Premises) : Frame 517 305 173 164 := by
  have lo : Wall 517 305 173 := carry (b := 516) (D := 304) (by decide) (by decide) (by decide) (w516 z).1
  have hi : Wall 517 306 164 := advance (b := 516) (by decide) (by decide) (weaken (E := 306) (w516 z).2.1 (by decide)) (by decide) (seed (h := 537) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 516) (w516 z).2.2 lo hi (by decide)

theorem w518 (z : Premises) : Frame 518 305 174 163 := by
  have lo : Wall 518 305 174 := advance (b := 517) (by decide) (by decide) (w517 z).1 (by decide) (seed (h := 559) (z.2.1.1.2.1.2.2.2.1) (by decide))
  have hi : Wall 518 306 163 := advance (b := 517) (by decide) (by decide) (w517 z).2.1 (by decide) (seed (h := 536) (Profile.pathBad 0 [679] (by decide +kernel)) (by decide))
  exact extend (b := 517) (w517 z).2.2 lo hi (by decide)

theorem w519 (z : Premises) : Frame 519 306 174 162 := by
  have lo : Wall 519 306 174 := carry (b := 518) (D := 305) (by decide) (by decide) (by decide) (w518 z).1
  have hi : Wall 519 307 162 := advance (b := 518) (by decide) (by decide) (weaken (E := 307) (w518 z).2.1 (by decide)) (by decide) (seed (h := 534) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 518) (w518 z).2.2 lo hi (by decide)

theorem w520 (z : Premises) : Frame 520 306 174 166 := by
  have lo : Wall 520 306 174 := advance (b := 519) (by decide) (by decide) (w519 z).1 (by decide) (seed (h := 560) (z.2.1.1.2.1.2.2.2.2) (by decide))
  have hi : Wall 520 307 166 := advance (b := 519) (by decide) (by decide) (w519 z).2.1 (by decide) (seed (h := 543) (Profile.pathBad 0 [684] (by decide +kernel)) (by decide))
  exact extend (b := 519) (w519 z).2.2 lo hi (by decide)

theorem w521 (z : Premises) : Frame 521 307 174 165 := by
  have lo : Wall 521 307 174 := carry (b := 520) (D := 306) (by decide) (by decide) (by decide) (w520 z).1
  have hi : Wall 521 308 165 := advance (b := 520) (by decide) (by decide) (weaken (E := 308) (w520 z).2.1 (by decide)) (by decide) (seed (h := 541) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 520) (w520 z).2.2 lo hi (by decide)

theorem w522 (z : Premises) : Frame 522 308 172 164 := by
  have lo : Wall 522 308 172 := advance (b := 521) (by decide) (by decide) (w521 z).2.1 (by decide) (seed (h := 556) (Profile.pathBad 0 [692, 690] (by decide +kernel)) (by decide))
  have hi : Wall 522 309 164 := advance (b := 521) (by decide) (by decide) (weaken (E := 309) (w521 z).2.1 (by decide)) (by decide) (seed (h := 539) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 521) (w521 z).2.2 lo hi (by decide)

theorem w523 (z : Premises) : Frame 523 308 176 163 := by
  have lo : Wall 523 308 176 := advance (b := 522) (by decide) (by decide) (w522 z).1 (by decide) (seed (h := 565) (z.2.1.1.2.2.1.1.1) (by decide))
  have hi : Wall 523 309 163 := advance (b := 522) (by decide) (by decide) (w522 z).2.1 (by decide) (seed (h := 538) (Profile.pathBad 0 [684] (by decide +kernel)) (by decide))
  exact extend (b := 522) (w522 z).2.2 lo hi (by decide)

theorem w524 (z : Premises) : Frame 524 309 176 162 := by
  have lo : Wall 524 309 176 := carry (b := 523) (D := 308) (by decide) (by decide) (by decide) (w523 z).1
  have hi : Wall 524 310 162 := advance (b := 523) (by decide) (by decide) (weaken (E := 310) (w523 z).2.1 (by decide)) (by decide) (seed (h := 536) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 523) (w523 z).2.2 lo hi (by decide)

theorem w525 (z : Premises) : Frame 525 309 176 167 := by
  have lo : Wall 525 309 176 := advance (b := 524) (by decide) (by decide) (w524 z).1 (by decide) (seed (h := 566) (z.2.1.1.2.2.1.1.2) (by decide))
  have hi : Wall 525 310 167 := advance (b := 524) (by decide) (by decide) (w524 z).2.1 (by decide) (seed (h := 547) (Profile.pathBad 0 [690] (by decide +kernel)) (by decide))
  exact extend (b := 524) (w524 z).2.2 lo hi (by decide)

theorem w526 (z : Premises) : Frame 526 310 176 166 := by
  have lo : Wall 526 310 176 := carry (b := 525) (D := 309) (by decide) (by decide) (by decide) (w525 z).1
  have hi : Wall 526 311 166 := advance (b := 525) (by decide) (by decide) (weaken (E := 311) (w525 z).2.1 (by decide)) (by decide) (seed (h := 545) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 525) (w525 z).2.2 lo hi (by decide)

theorem w527 (z : Premises) : Frame 527 310 181 171 := by
  have lo : Wall 527 310 181 := advance (b := 526) (by decide) (by decide) (w526 z).1 (by decide) (seed (h := 577) (z.2.1.1.2.2.1.2.1) (by decide))
  have hi : Wall 527 311 171 := advance (b := 526) (by decide) (by decide) (w526 z).2.1 (by decide) (seed (h := 556) (Profile.pathBad 0 [696] (by decide +kernel)) (by decide))
  exact extend (b := 526) (w526 z).2.2 lo hi (by decide)

theorem w528 (z : Premises) : Frame 528 311 181 170 := by
  have lo : Wall 528 311 181 := carry (b := 527) (D := 310) (by decide) (by decide) (by decide) (w527 z).1
  have hi : Wall 528 312 170 := advance (b := 527) (by decide) (by decide) (weaken (E := 312) (w527 z).2.1 (by decide)) (by decide) (seed (h := 554) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 527) (w527 z).2.2 lo hi (by decide)

theorem w529 (z : Premises) : Frame 529 312 171 169 := by
  have lo : Wall 529 312 171 := advance (b := 528) (by decide) (by decide) (w528 z).2.1 (by decide) (seed (h := 557) (z.2.1.1.2.2.1.2.2.1) (by decide))
  have hi : Wall 529 313 169 := advance (b := 528) (by decide) (by decide) (weaken (E := 313) (w528 z).2.1 (by decide)) (by decide) (seed (h := 552) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 528) (w528 z).2.2 lo hi (by decide)

theorem w530 (z : Premises) : Frame 530 312 178 168 := by
  have lo : Wall 530 312 178 := advance (b := 529) (by decide) (by decide) (w529 z).1 (by decide) (seed (h := 572) (z.2.1.1.2.2.1.2.2.2) (by decide))
  have hi : Wall 530 313 168 := advance (b := 529) (by decide) (by decide) (w529 z).2.1 (by decide) (seed (h := 551) (Profile.pathBad 0 [696] (by decide +kernel)) (by decide))
  exact extend (b := 529) (w529 z).2.2 lo hi (by decide)

theorem w531 (z : Premises) : Frame 531 313 178 167 := by
  have lo : Wall 531 313 178 := carry (b := 530) (D := 312) (by decide) (by decide) (by decide) (w530 z).1
  have hi : Wall 531 314 167 := advance (b := 530) (by decide) (by decide) (weaken (E := 314) (w530 z).2.1 (by decide)) (by decide) (seed (h := 549) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 530) (w530 z).2.2 lo hi (by decide)

theorem w532 (z : Premises) : Frame 532 313 179 171 := by
  have lo : Wall 532 313 179 := advance (b := 531) (by decide) (by decide) (w531 z).1 (by decide) (seed (h := 575) (z.2.1.1.2.2.2.1.1) (by decide))
  have hi : Wall 532 314 171 := advance (b := 531) (by decide) (by decide) (w531 z).2.1 (by decide) (seed (h := 558) (Profile.pathBad 0 [701] (by decide +kernel)) (by decide))
  exact extend (b := 531) (w531 z).2.2 lo hi (by decide)

theorem w533 (z : Premises) : Frame 533 314 179 170 := by
  have lo : Wall 533 314 179 := carry (b := 532) (D := 313) (by decide) (by decide) (by decide) (w532 z).1
  have hi : Wall 533 315 170 := advance (b := 532) (by decide) (by decide) (weaken (E := 315) (w532 z).2.1 (by decide)) (by decide) (seed (h := 556) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 532) (w532 z).2.2 lo hi (by decide)

theorem w534 (z : Premises) : Frame 534 315 179 169 := by
  have lo : Wall 534 315 179 := carry (b := 533) (D := 314) (by decide) (by decide) (by decide) (w533 z).1
  have hi : Wall 534 316 169 := advance (b := 533) (by decide) (by decide) (weaken (E := 316) (w533 z).2.1 (by decide)) (by decide) (seed (h := 554) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 533) (w533 z).2.2 lo hi (by decide)

theorem w535 (z : Premises) : Frame 535 315 180 168 := by
  have lo : Wall 535 315 180 := advance (b := 534) (by decide) (by decide) (w534 z).1 (by decide) (seed (h := 578) (z.2.1.1.2.2.2.1.2.1) (by decide))
  have hi : Wall 535 316 168 := advance (b := 534) (by decide) (by decide) (w534 z).2.1 (by decide) (seed (h := 553) (Profile.pathBad 0 [701] (by decide +kernel)) (by decide))
  exact extend (b := 534) (w534 z).2.2 lo hi (by decide)

theorem w536 (z : Premises) : Frame 536 316 180 167 := by
  have lo : Wall 536 316 180 := carry (b := 535) (D := 315) (by decide) (by decide) (by decide) (w535 z).1
  have hi : Wall 536 317 167 := advance (b := 535) (by decide) (by decide) (weaken (E := 317) (w535 z).2.1 (by decide)) (by decide) (seed (h := 551) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 535) (w535 z).2.2 lo hi (by decide)

theorem w537 (z : Premises) : Frame 537 316 180 171 := by
  have lo : Wall 537 316 180 := advance (b := 536) (by decide) (by decide) (w536 z).1 (by decide) (seed (h := 579) (z.2.1.1.2.2.2.1.2.2) (by decide))
  have hi : Wall 537 317 171 := advance (b := 536) (by decide) (by decide) (w536 z).2.1 (by decide) (seed (h := 560) (Profile.pathBad 0 [706] (by decide +kernel)) (by decide))
  exact extend (b := 536) (w536 z).2.2 lo hi (by decide)

theorem w538 (z : Premises) : Frame 538 317 180 170 := by
  have lo : Wall 538 317 180 := carry (b := 537) (D := 316) (by decide) (by decide) (by decide) (w537 z).1
  have hi : Wall 538 318 170 := advance (b := 537) (by decide) (by decide) (weaken (E := 318) (w537 z).2.1 (by decide)) (by decide) (seed (h := 558) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 537) (w537 z).2.2 lo hi (by decide)

theorem w539 (z : Premises) : Frame 539 318 176 169 := by
  have lo : Wall 539 318 176 := advance (b := 538) (by decide) (by decide) (w538 z).2.1 (by decide) (seed (h := 571) (Profile.pathBad 0 [713, 711] (by decide +kernel)) (by decide))
  have hi : Wall 539 319 169 := advance (b := 538) (by decide) (by decide) (weaken (E := 319) (w538 z).2.1 (by decide)) (by decide) (seed (h := 556) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 538) (w538 z).2.2 lo hi (by decide)

theorem w540 (z : Premises) : Frame 540 318 180 168 := by
  have lo : Wall 540 318 180 := advance (b := 539) (by decide) (by decide) (w539 z).1 (by decide) (seed (h := 580) (z.2.1.1.2.2.2.2.1) (by decide))
  have hi : Wall 540 319 168 := advance (b := 539) (by decide) (by decide) (w539 z).2.1 (by decide) (seed (h := 555) (Profile.pathBad 0 [706] (by decide +kernel)) (by decide))
  exact extend (b := 539) (w539 z).2.2 lo hi (by decide)

theorem w541 (z : Premises) : Frame 541 319 180 167 := by
  have lo : Wall 541 319 180 := carry (b := 540) (D := 318) (by decide) (by decide) (by decide) (w540 z).1
  have hi : Wall 541 320 167 := advance (b := 540) (by decide) (by decide) (weaken (E := 320) (w540 z).2.1 (by decide)) (by decide) (seed (h := 553) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 540) (w540 z).2.2 lo hi (by decide)

theorem w542 (z : Premises) : Frame 542 319 182 172 := by
  have lo : Wall 542 319 182 := advance (b := 541) (by decide) (by decide) (w541 z).1 (by decide) (seed (h := 585) (z.2.1.1.2.2.2.2.2.1) (by decide))
  have hi : Wall 542 320 172 := advance (b := 541) (by decide) (by decide) (w541 z).2.1 (by decide) (seed (h := 564) (Profile.pathBad 0 [712] (by decide +kernel)) (by decide))
  exact extend (b := 541) (w541 z).2.2 lo hi (by decide)

theorem w543 (z : Premises) : Frame 543 320 182 171 := by
  have lo : Wall 543 320 182 := carry (b := 542) (D := 319) (by decide) (by decide) (by decide) (w542 z).1
  have hi : Wall 543 321 171 := advance (b := 542) (by decide) (by decide) (weaken (E := 321) (w542 z).2.1 (by decide)) (by decide) (seed (h := 562) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 542) (w542 z).2.2 lo hi (by decide)

theorem w544 (z : Premises) : Frame 544 320 186 176 := by
  have lo : Wall 544 320 186 := advance (b := 543) (by decide) (by decide) (w543 z).1 (by decide) (seed (h := 594) (z.2.1.1.2.2.2.2.2.2) (by decide))
  have hi : Wall 544 321 176 := advance (b := 543) (by decide) (by decide) (w543 z).2.1 (by decide) (seed (h := 573) (Profile.pathBad 0 [718] (by decide +kernel)) (by decide))
  exact extend (b := 543) (w543 z).2.2 lo hi (by decide)

theorem w545 (z : Premises) : Frame 545 321 186 175 := by
  have lo : Wall 545 321 186 := carry (b := 544) (D := 320) (by decide) (by decide) (by decide) (w544 z).1
  have hi : Wall 545 322 175 := advance (b := 544) (by decide) (by decide) (weaken (E := 322) (w544 z).2.1 (by decide)) (by decide) (seed (h := 571) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 544) (w544 z).2.2 lo hi (by decide)

theorem w546 (z : Premises) : Frame 546 322 177 174 := by
  have lo : Wall 546 322 177 := advance (b := 545) (by decide) (by decide) (w545 z).2.1 (by decide) (seed (h := 576) (z.2.1.2.1.1.1.1.1) (by decide))
  have hi : Wall 546 323 174 := advance (b := 545) (by decide) (by decide) (weaken (E := 323) (w545 z).2.1 (by decide)) (by decide) (seed (h := 569) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 545) (w545 z).2.2 lo hi (by decide)

theorem w547 (z : Premises) : Frame 547 322 184 173 := by
  have lo : Wall 547 322 184 := advance (b := 546) (by decide) (by decide) (w546 z).1 (by decide) (seed (h := 591) (z.2.1.2.1.1.1.1.2) (by decide))
  have hi : Wall 547 323 173 := advance (b := 546) (by decide) (by decide) (w546 z).2.1 (by decide) (seed (h := 568) (Profile.pathBad 0 [718] (by decide +kernel)) (by decide))
  exact extend (b := 546) (w546 z).2.2 lo hi (by decide)

theorem w548 (z : Premises) : Frame 548 323 184 172 := by
  have lo : Wall 548 323 184 := carry (b := 547) (D := 322) (by decide) (by decide) (by decide) (w547 z).1
  have hi : Wall 548 324 172 := advance (b := 547) (by decide) (by decide) (weaken (E := 324) (w547 z).2.1 (by decide)) (by decide) (seed (h := 566) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 547) (w547 z).2.2 lo hi (by decide)

theorem w549 (z : Premises) : Frame 549 323 184 176 := by
  have lo : Wall 549 323 184 := advance (b := 548) (by decide) (by decide) (w548 z).1 (by decide) (seed (h := 592) (z.2.1.2.1.1.1.2.1) (by decide))
  have hi : Wall 549 324 176 := advance (b := 548) (by decide) (by decide) (w548 z).2.1 (by decide) (seed (h := 575) (Profile.pathBad 0 [723] (by decide +kernel)) (by decide))
  exact extend (b := 548) (w548 z).2.2 lo hi (by decide)

theorem w550 (z : Premises) : Frame 550 324 184 175 := by
  have lo : Wall 550 324 184 := carry (b := 549) (D := 323) (by decide) (by decide) (by decide) (w549 z).1
  have hi : Wall 550 325 175 := advance (b := 549) (by decide) (by decide) (weaken (E := 325) (w549 z).2.1 (by decide)) (by decide) (seed (h := 573) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 549) (w549 z).2.2 lo hi (by decide)

theorem w551 (z : Premises) : Frame 551 325 182 174 := by
  have lo : Wall 551 325 182 := advance (b := 550) (by decide) (by decide) (w550 z).2.1 (by decide) (seed (h := 588) (Profile.pathBad 0 [731, 729] (by decide +kernel)) (by decide))
  have hi : Wall 551 326 174 := advance (b := 550) (by decide) (by decide) (weaken (E := 326) (w550 z).2.1 (by decide)) (by decide) (seed (h := 571) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 550) (w550 z).2.2 lo hi (by decide)

theorem w552 (z : Premises) : Frame 552 325 184 173 := by
  have lo : Wall 552 325 184 := advance (b := 551) (by decide) (by decide) (w551 z).1 (by decide) (seed (h := 593) (z.2.1.2.1.1.1.2.2.1) (by decide))
  have hi : Wall 552 326 173 := advance (b := 551) (by decide) (by decide) (w551 z).2.1 (by decide) (seed (h := 570) (Profile.pathBad 0 [723] (by decide +kernel)) (by decide))
  exact extend (b := 551) (w551 z).2.2 lo hi (by decide)

theorem w553 (z : Premises) : Frame 553 326 184 172 := by
  have lo : Wall 553 326 184 := carry (b := 552) (D := 325) (by decide) (by decide) (by decide) (w552 z).1
  have hi : Wall 553 327 172 := advance (b := 552) (by decide) (by decide) (weaken (E := 327) (w552 z).2.1 (by decide)) (by decide) (seed (h := 568) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 552) (w552 z).2.2 lo hi (by decide)

theorem w554 (z : Premises) : Frame 554 326 186 176 := by
  have lo : Wall 554 326 186 := advance (b := 553) (by decide) (by decide) (w553 z).1 (by decide) (seed (h := 598) (z.2.1.2.1.1.1.2.2.2) (by decide))
  have hi : Wall 554 327 176 := advance (b := 553) (by decide) (by decide) (w553 z).2.1 (by decide) (seed (h := 577) (Profile.pathBad 0 [728] (by decide +kernel)) (by decide))
  exact extend (b := 553) (w553 z).2.2 lo hi (by decide)

theorem w555 (z : Premises) : Frame 555 327 186 175 := by
  have lo : Wall 555 327 186 := carry (b := 554) (D := 326) (by decide) (by decide) (by decide) (w554 z).1
  have hi : Wall 555 328 175 := advance (b := 554) (by decide) (by decide) (weaken (E := 328) (w554 z).2.1 (by decide)) (by decide) (seed (h := 575) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 554) (w554 z).2.2 lo hi (by decide)

theorem w556 (z : Premises) : Frame 556 328 181 174 := by
  have lo : Wall 556 328 181 := advance (b := 555) (by decide) (by decide) (w555 z).2.1 (by decide) (seed (h := 588) (Profile.pathBad 0 [735] (by decide +kernel)) (by decide))
  have hi : Wall 556 329 174 := advance (b := 555) (by decide) (by decide) (weaken (E := 329) (w555 z).2.1 (by decide)) (by decide) (seed (h := 573) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 555) (w555 z).2.2 lo hi (by decide)

theorem w557 (z : Premises) : Frame 557 328 186 174 := by
  have lo : Wall 557 328 186 := advance (b := 556) (by decide) (by decide) (w556 z).1 (by decide) (seed (h := 599) (z.2.1.2.1.1.2.1.1) (by decide))
  have hi : Wall 557 329 174 := advance (b := 556) (by decide) (by decide) (w556 z).2.1 (by decide) (seed (h := 574) (Profile.pathBad 0 [729] (by decide +kernel)) (by decide))
  exact extend (b := 556) (w556 z).2.2 lo hi (by decide)

theorem w558 (z : Premises) : Frame 558 329 186 173 := by
  have lo : Wall 558 329 186 := carry (b := 557) (D := 328) (by decide) (by decide) (by decide) (w557 z).1
  have hi : Wall 558 330 173 := advance (b := 557) (by decide) (by decide) (weaken (E := 330) (w557 z).2.1 (by decide)) (by decide) (seed (h := 572) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 557) (w557 z).2.2 lo hi (by decide)

theorem w559 (z : Premises) : Frame 559 329 187 177 := by
  have lo : Wall 559 329 187 := advance (b := 558) (by decide) (by decide) (w558 z).1 (by decide) (seed (h := 602) (z.2.1.2.1.1.2.1.2.1) (by decide))
  have hi : Wall 559 330 177 := advance (b := 558) (by decide) (by decide) (w558 z).2.1 (by decide) (seed (h := 581) (Profile.pathBad 0 [734] (by decide +kernel)) (by decide))
  exact extend (b := 558) (w558 z).2.2 lo hi (by decide)

theorem w560 (z : Premises) : Frame 560 330 187 176 := by
  have lo : Wall 560 330 187 := carry (b := 559) (D := 329) (by decide) (by decide) (by decide) (w559 z).1
  have hi : Wall 560 331 176 := advance (b := 559) (by decide) (by decide) (weaken (E := 331) (w559 z).2.1 (by decide)) (by decide) (seed (h := 579) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 559) (w559 z).2.2 lo hi (by decide)

theorem w561 (z : Premises) : Frame 561 330 191 180 := by
  have lo : Wall 561 330 191 := advance (b := 560) (by decide) (by decide) (w560 z).1 (by decide) (seed (h := 611) (z.2.1.2.1.1.2.1.2.2) (by decide))
  have hi : Wall 561 331 180 := advance (b := 560) (by decide) (by decide) (w560 z).2.1 (by decide) (seed (h := 588) (Profile.pathBad 0 [739] (by decide +kernel)) (by decide))
  exact extend (b := 560) (w560 z).2.2 lo hi (by decide)

theorem w562 (z : Premises) : Frame 562 331 191 179 := by
  have lo : Wall 562 331 191 := carry (b := 561) (D := 330) (by decide) (by decide) (by decide) (w561 z).1
  have hi : Wall 562 332 179 := advance (b := 561) (by decide) (by decide) (weaken (E := 332) (w561 z).2.1 (by decide)) (by decide) (seed (h := 586) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 561) (w561 z).2.2 lo hi (by decide)

theorem w563 (z : Premises) : Frame 563 332 182 178 := by
  have lo : Wall 563 332 182 := advance (b := 562) (by decide) (by decide) (w562 z).2.1 (by decide) (seed (h := 593) (z.2.1.2.1.1.2.2.1) (by decide))
  have hi : Wall 563 333 178 := advance (b := 562) (by decide) (by decide) (weaken (E := 333) (w562 z).2.1 (by decide)) (by decide) (seed (h := 584) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 562) (w562 z).2.2 lo hi (by decide)

theorem w564 (z : Premises) : Frame 564 332 189 177 := by
  have lo : Wall 564 332 189 := advance (b := 563) (by decide) (by decide) (w563 z).1 (by decide) (seed (h := 608) (z.2.1.2.1.1.2.2.2.1) (by decide))
  have hi : Wall 564 333 177 := advance (b := 563) (by decide) (by decide) (w563 z).2.1 (by decide) (seed (h := 583) (Profile.pathBad 0 [739] (by decide +kernel)) (by decide))
  exact extend (b := 563) (w563 z).2.2 lo hi (by decide)

theorem w565 (z : Premises) : Frame 565 333 189 176 := by
  have lo : Wall 565 333 189 := carry (b := 564) (D := 332) (by decide) (by decide) (by decide) (w564 z).1
  have hi : Wall 565 334 176 := advance (b := 564) (by decide) (by decide) (weaken (E := 334) (w564 z).2.1 (by decide)) (by decide) (seed (h := 581) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 564) (w564 z).2.2 lo hi (by decide)

theorem w566 (z : Premises) : Frame 566 333 189 181 := by
  have lo : Wall 566 333 189 := advance (b := 565) (by decide) (by decide) (w565 z).1 (by decide) (seed (h := 609) (z.2.1.2.1.1.2.2.2.2) (by decide))
  have hi : Wall 566 334 181 := advance (b := 565) (by decide) (by decide) (w565 z).2.1 (by decide) (seed (h := 592) (Profile.pathBad 0 [745] (by decide +kernel)) (by decide))
  exact extend (b := 565) (w565 z).2.2 lo hi (by decide)

theorem w567 (z : Premises) : Frame 567 334 189 180 := by
  have lo : Wall 567 334 189 := carry (b := 566) (D := 333) (by decide) (by decide) (by decide) (w566 z).1
  have hi : Wall 567 335 180 := advance (b := 566) (by decide) (by decide) (weaken (E := 335) (w566 z).2.1 (by decide)) (by decide) (seed (h := 590) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 566) (w566 z).2.2 lo hi (by decide)

theorem w568 (z : Premises) : Frame 568 335 186 179 := by
  have lo : Wall 568 335 186 := advance (b := 567) (by decide) (by decide) (w567 z).2.1 (by decide) (seed (h := 603) (Profile.pathBad 0 [752, 750] (by decide +kernel)) (by decide))
  have hi : Wall 568 336 179 := advance (b := 567) (by decide) (by decide) (weaken (E := 336) (w567 z).2.1 (by decide)) (by decide) (seed (h := 588) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 567) (w567 z).2.2 lo hi (by decide)

theorem w569 (z : Premises) : Frame 569 335 190 178 := by
  have lo : Wall 569 335 190 := advance (b := 568) (by decide) (by decide) (w568 z).1 (by decide) (seed (h := 612) (z.2.1.2.1.2.1.1.1) (by decide))
  have hi : Wall 569 336 178 := advance (b := 568) (by decide) (by decide) (w568 z).2.1 (by decide) (seed (h := 587) (Profile.pathBad 0 [745] (by decide +kernel)) (by decide))
  exact extend (b := 568) (w568 z).2.2 lo hi (by decide)

theorem w570 (z : Premises) : Frame 570 336 190 177 := by
  have lo : Wall 570 336 190 := carry (b := 569) (D := 335) (by decide) (by decide) (by decide) (w569 z).1
  have hi : Wall 570 337 177 := advance (b := 569) (by decide) (by decide) (weaken (E := 337) (w569 z).2.1 (by decide)) (by decide) (seed (h := 585) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 569) (w569 z).2.2 lo hi (by decide)

theorem w571 (z : Premises) : Frame 571 336 192 181 := by
  have lo : Wall 571 336 192 := advance (b := 570) (by decide) (by decide) (w570 z).1 (by decide) (seed (h := 617) (z.2.1.2.1.2.1.1.2) (by decide))
  have hi : Wall 571 337 181 := advance (b := 570) (by decide) (by decide) (w570 z).2.1 (by decide) (seed (h := 594) (Profile.pathBad 0 [750] (by decide +kernel)) (by decide))
  exact extend (b := 570) (w570 z).2.2 lo hi (by decide)

theorem w572 (z : Premises) : Frame 572 337 192 180 := by
  have lo : Wall 572 337 192 := carry (b := 571) (D := 336) (by decide) (by decide) (by decide) (w571 z).1
  have hi : Wall 572 338 180 := advance (b := 571) (by decide) (by decide) (weaken (E := 338) (w571 z).2.1 (by decide)) (by decide) (seed (h := 592) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 571) (w571 z).2.2 lo hi (by decide)

theorem w573 (z : Premises) : Frame 573 338 185 179 := by
  have lo : Wall 573 338 185 := advance (b := 572) (by decide) (by decide) (w572 z).2.1 (by decide) (seed (h := 603) (Profile.pathBad 0 [756] (by decide +kernel)) (by decide))
  have hi : Wall 573 339 179 := advance (b := 572) (by decide) (by decide) (weaken (E := 339) (w572 z).2.1 (by decide)) (by decide) (seed (h := 590) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 572) (w572 z).2.2 lo hi (by decide)

theorem w574 (z : Premises) : Frame 574 338 191 179 := by
  have lo : Wall 574 338 191 := advance (b := 573) (by decide) (by decide) (w573 z).1 (by decide) (seed (h := 616) (z.2.1.2.1.2.1.2.1) (by decide))
  have hi : Wall 574 339 179 := advance (b := 573) (by decide) (by decide) (w573 z).2.1 (by decide) (seed (h := 591) (Profile.pathBad 0 [751] (by decide +kernel)) (by decide))
  exact extend (b := 573) (w573 z).2.2 lo hi (by decide)

theorem w575 (z : Premises) : Frame 575 339 191 178 := by
  have lo : Wall 575 339 191 := carry (b := 574) (D := 338) (by decide) (by decide) (by decide) (w574 z).1
  have hi : Wall 575 340 178 := advance (b := 574) (by decide) (by decide) (weaken (E := 340) (w574 z).2.1 (by decide)) (by decide) (seed (h := 589) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 574) (w574 z).2.2 lo hi (by decide)

theorem w576 (z : Premises) : Frame 576 339 193 182 := by
  have lo : Wall 576 339 193 := advance (b := 575) (by decide) (by decide) (w575 z).1 (by decide) (seed (h := 621) (z.2.1.2.1.2.1.2.2.1) (by decide))
  have hi : Wall 576 340 182 := advance (b := 575) (by decide) (by decide) (w575 z).2.1 (by decide) (seed (h := 598) (Profile.pathBad 0 [756] (by decide +kernel)) (by decide))
  exact extend (b := 575) (w575 z).2.2 lo hi (by decide)

theorem w577 (z : Premises) : Frame 577 340 193 181 := by
  have lo : Wall 577 340 193 := carry (b := 576) (D := 339) (by decide) (by decide) (by decide) (w576 z).1
  have hi : Wall 577 341 181 := advance (b := 576) (by decide) (by decide) (weaken (E := 341) (w576 z).2.1 (by decide)) (by decide) (seed (h := 596) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 576) (w576 z).2.2 lo hi (by decide)

theorem w578 (z : Premises) : Frame 578 340 195 185 := by
  have lo : Wall 578 340 195 := advance (b := 577) (by decide) (by decide) (w577 z).1 (by decide) (seed (h := 626) (z.2.1.2.1.2.1.2.2.2) (by decide))
  have hi : Wall 578 341 185 := advance (b := 577) (by decide) (by decide) (w577 z).2.1 (by decide) (seed (h := 605) (Profile.pathBad 0 [761] (by decide +kernel)) (by decide))
  exact extend (b := 577) (w577 z).2.2 lo hi (by decide)

theorem w579 (z : Premises) : Frame 579 341 195 184 := by
  have lo : Wall 579 341 195 := carry (b := 578) (D := 340) (by decide) (by decide) (by decide) (w578 z).1
  have hi : Wall 579 342 184 := advance (b := 578) (by decide) (by decide) (weaken (E := 342) (w578 z).2.1 (by decide)) (by decide) (seed (h := 603) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 578) (w578 z).2.2 lo hi (by decide)

theorem w580 (z : Premises) : Frame 580 342 192 183 := by
  have lo : Wall 580 342 192 := advance (b := 579) (by decide) (by decide) (w579 z).2.1 (by decide) (seed (h := 620) (Profile.pathBad 0 [770, 768] (by decide +kernel)) (by decide))
  have hi : Wall 580 343 183 := advance (b := 579) (by decide) (by decide) (weaken (E := 343) (w579 z).2.1 (by decide)) (by decide) (seed (h := 601) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 579) (w579 z).2.2 lo hi (by decide)

theorem w581 (z : Premises) : Frame 581 342 194 182 := by
  have lo : Wall 581 342 194 := advance (b := 580) (by decide) (by decide) (w580 z).1 (by decide) (seed (h := 625) (z.2.1.2.1.2.2.1.1) (by decide))
  have hi : Wall 581 343 182 := advance (b := 580) (by decide) (by decide) (w580 z).2.1 (by decide) (seed (h := 600) (Profile.pathBad 0 [761] (by decide +kernel)) (by decide))
  exact extend (b := 580) (w580 z).2.2 lo hi (by decide)

theorem w582 (z : Premises) : Frame 582 343 194 181 := by
  have lo : Wall 582 343 194 := carry (b := 581) (D := 342) (by decide) (by decide) (by decide) (w581 z).1
  have hi : Wall 582 344 181 := advance (b := 581) (by decide) (by decide) (weaken (E := 344) (w581 z).2.1 (by decide)) (by decide) (seed (h := 598) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 581) (w581 z).2.2 lo hi (by decide)

theorem w583 (z : Premises) : Frame 583 343 196 186 := by
  have lo : Wall 583 343 196 := advance (b := 582) (by decide) (by decide) (w582 z).1 (by decide) (seed (h := 630) (z.2.1.2.1.2.2.1.2.1) (by decide))
  have hi : Wall 583 344 186 := advance (b := 582) (by decide) (by decide) (w582 z).2.1 (by decide) (seed (h := 609) (Profile.pathBad 0 [767] (by decide +kernel)) (by decide))
  exact extend (b := 582) (w582 z).2.2 lo hi (by decide)

theorem w584 (z : Premises) : Frame 584 344 196 185 := by
  have lo : Wall 584 344 196 := carry (b := 583) (D := 343) (by decide) (by decide) (by decide) (w583 z).1
  have hi : Wall 584 345 185 := advance (b := 583) (by decide) (by decide) (weaken (E := 345) (w583 z).2.1 (by decide)) (by decide) (seed (h := 607) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 583) (w583 z).2.2 lo hi (by decide)

theorem w585 (z : Premises) : Frame 585 345 190 184 := by
  have lo : Wall 585 345 190 := advance (b := 584) (by decide) (by decide) (w584 z).2.1 (by decide) (seed (h := 618) (Profile.pathBad 0 [773] (by decide +kernel)) (by decide))
  have hi : Wall 585 346 184 := advance (b := 584) (by decide) (by decide) (weaken (E := 346) (w584 z).2.1 (by decide)) (by decide) (seed (h := 605) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 584) (w584 z).2.2 lo hi (by decide)

theorem w586 (z : Premises) : Frame 586 345 195 183 := by
  have lo : Wall 586 345 195 := advance (b := 585) (by decide) (by decide) (w585 z).1 (by decide) (seed (h := 629) (z.2.1.2.1.2.2.1.2.2) (by decide))
  have hi : Wall 586 346 183 := advance (b := 585) (by decide) (by decide) (w585 z).2.1 (by decide) (seed (h := 604) (Profile.pathBad 0 [767] (by decide +kernel)) (by decide))
  exact extend (b := 585) (w585 z).2.2 lo hi (by decide)

theorem w587 (z : Premises) : Frame 587 346 195 182 := by
  have lo : Wall 587 346 195 := carry (b := 586) (D := 345) (by decide) (by decide) (by decide) (w586 z).1
  have hi : Wall 587 347 182 := advance (b := 586) (by decide) (by decide) (weaken (E := 347) (w586 z).2.1 (by decide)) (by decide) (seed (h := 602) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 586) (w586 z).2.2 lo hi (by decide)

theorem w588 (z : Premises) : Frame 588 346 197 186 := by
  have lo : Wall 588 346 197 := advance (b := 587) (by decide) (by decide) (w587 z).1 (by decide) (seed (h := 634) (z.2.1.2.1.2.2.2.1) (by decide))
  have hi : Wall 588 347 186 := advance (b := 587) (by decide) (by decide) (w587 z).2.1 (by decide) (seed (h := 611) (Profile.pathBad 0 [772] (by decide +kernel)) (by decide))
  exact extend (b := 587) (w587 z).2.2 lo hi (by decide)

theorem w589 (z : Premises) : Frame 589 347 197 185 := by
  have lo : Wall 589 347 197 := carry (b := 588) (D := 346) (by decide) (by decide) (by decide) (w588 z).1
  have hi : Wall 589 348 185 := advance (b := 588) (by decide) (by decide) (weaken (E := 348) (w588 z).2.1 (by decide)) (by decide) (seed (h := 609) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 588) (w588 z).2.2 lo hi (by decide)

theorem w590 (z : Premises) : Frame 590 348 190 184 := by
  have lo : Wall 590 348 190 := advance (b := 589) (by decide) (by decide) (w589 z).2.1 (by decide) (seed (h := 620) (Profile.pathBad 0 [778] (by decide +kernel)) (by decide))
  have hi : Wall 590 349 184 := advance (b := 589) (by decide) (by decide) (weaken (E := 349) (w589 z).2.1 (by decide)) (by decide) (seed (h := 607) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 589) (w589 z).2.2 lo hi (by decide)

theorem w591 (z : Premises) : Frame 591 348 197 184 := by
  have lo : Wall 591 348 197 := advance (b := 590) (by decide) (by decide) (w590 z).1 (by decide) (seed (h := 635) (z.2.1.2.1.2.2.2.2.1) (by decide))
  have hi : Wall 591 349 184 := advance (b := 590) (by decide) (by decide) (w590 z).2.1 (by decide) (seed (h := 608) (Profile.pathBad 0 [773] (by decide +kernel)) (by decide))
  exact extend (b := 590) (w590 z).2.2 lo hi (by decide)

theorem w592 (z : Premises) : Frame 592 349 197 183 := by
  have lo : Wall 592 349 197 := carry (b := 591) (D := 348) (by decide) (by decide) (by decide) (w591 z).1
  have hi : Wall 592 350 183 := advance (b := 591) (by decide) (by decide) (weaken (E := 350) (w591 z).2.1 (by decide)) (by decide) (seed (h := 606) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 591) (w591 z).2.2 lo hi (by decide)

theorem w593 (z : Premises) : Frame 593 349 198 187 := by
  have lo : Wall 593 349 198 := advance (b := 592) (by decide) (by decide) (w592 z).1 (by decide) (seed (h := 638) (z.2.1.2.1.2.2.2.2.2) (by decide))
  have hi : Wall 593 350 187 := advance (b := 592) (by decide) (by decide) (w592 z).2.1 (by decide) (seed (h := 615) (Profile.pathBad 0 [778] (by decide +kernel)) (by decide))
  exact extend (b := 592) (w592 z).2.2 lo hi (by decide)

theorem w594 (z : Premises) : Frame 594 350 198 186 := by
  have lo : Wall 594 350 198 := carry (b := 593) (D := 349) (by decide) (by decide) (by decide) (w593 z).1
  have hi : Wall 594 351 186 := advance (b := 593) (by decide) (by decide) (weaken (E := 351) (w593 z).2.1 (by decide)) (by decide) (seed (h := 613) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 593) (w593 z).2.2 lo hi (by decide)

theorem w595 (z : Premises) : Frame 595 350 200 190 := by
  have lo : Wall 595 350 200 := advance (b := 594) (by decide) (by decide) (w594 z).1 (by decide) (seed (h := 643) (z.2.1.2.2.1.1.1.1) (by decide))
  have hi : Wall 595 351 190 := advance (b := 594) (by decide) (by decide) (w594 z).2.1 (by decide) (seed (h := 622) (Profile.pathBad 0 [783] (by decide +kernel)) (by decide))
  exact extend (b := 594) (w594 z).2.2 lo hi (by decide)

theorem w596 (z : Premises) : Frame 596 351 200 189 := by
  have lo : Wall 596 351 200 := carry (b := 595) (D := 350) (by decide) (by decide) (by decide) (w595 z).1
  have hi : Wall 596 352 189 := advance (b := 595) (by decide) (by decide) (weaken (E := 352) (w595 z).2.1 (by decide)) (by decide) (seed (h := 620) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 595) (w595 z).2.2 lo hi (by decide)

theorem w597 (z : Premises) : Frame 597 352 195 188 := by
  have lo : Wall 597 352 195 := advance (b := 596) (by decide) (by decide) (w596 z).2.1 (by decide) (seed (h := 633) (Profile.pathBad 0 [790, 788] (by decide +kernel)) (by decide))
  have hi : Wall 597 353 188 := advance (b := 596) (by decide) (by decide) (weaken (E := 353) (w596 z).2.1 (by decide)) (by decide) (seed (h := 618) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 596) (w596 z).2.2 lo hi (by decide)

theorem w598 (z : Premises) : Frame 598 352 199 187 := by
  have lo : Wall 598 352 199 := advance (b := 597) (by decide) (by decide) (w597 z).1 (by decide) (seed (h := 642) (z.2.1.2.2.1.1.1.2) (by decide))
  have hi : Wall 598 353 187 := advance (b := 597) (by decide) (by decide) (w597 z).2.1 (by decide) (seed (h := 617) (Profile.pathBad 0 [783] (by decide +kernel)) (by decide))
  exact extend (b := 597) (w597 z).2.2 lo hi (by decide)

theorem w599 (z : Premises) : Frame 599 353 199 186 := by
  have lo : Wall 599 353 199 := carry (b := 598) (D := 352) (by decide) (by decide) (by decide) (w598 z).1
  have hi : Wall 599 354 186 := advance (b := 598) (by decide) (by decide) (weaken (E := 354) (w598 z).2.1 (by decide)) (by decide) (seed (h := 615) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 598) (w598 z).2.2 lo hi (by decide)

theorem w600 (z : Premises) : Frame 600 353 200 190 := by
  have lo : Wall 600 353 200 := advance (b := 599) (by decide) (by decide) (w599 z).1 (by decide) (seed (h := 645) (z.2.1.2.2.1.1.2.1) (by decide))
  have hi : Wall 600 354 190 := advance (b := 599) (by decide) (by decide) (w599 z).2.1 (by decide) (seed (h := 624) (Profile.pathBad 0 [788] (by decide +kernel)) (by decide))
  exact extend (b := 599) (w599 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
