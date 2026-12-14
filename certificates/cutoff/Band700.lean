import Band600
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w601 (z : Premises) : Frame 601 354 200 189 := by
  have lo : Wall 601 354 200 := carry (b := 600) (D := 353) (by decide) (by decide) (by decide) (w600 z).1
  have hi : Wall 601 355 189 := advance (b := 600) (by decide) (by decide) (weaken (E := 355) (w600 z).2.1 (by decide)) (by decide) (seed (h := 622) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 600) (w600 z).2.2 lo hi (by decide)

theorem w602 (z : Premises) : Frame 602 355 195 188 := by
  have lo : Wall 602 355 195 := advance (b := 601) (by decide) (by decide) (w601 z).2.1 (by decide) (seed (h := 635) (Profile.pathBad 0 [795] (by decide +kernel)) (by decide))
  have hi : Wall 602 356 188 := advance (b := 601) (by decide) (by decide) (weaken (E := 356) (w601 z).2.1 (by decide)) (by decide) (seed (h := 620) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 601) (w601 z).2.2 lo hi (by decide)

theorem w603 (z : Premises) : Frame 603 355 201 188 := by
  have lo : Wall 603 355 201 := advance (b := 602) (by decide) (by decide) (w602 z).1 (by decide) (seed (h := 648) (z.2.1.2.2.1.1.2.2.1) (by decide))
  have hi : Wall 603 356 188 := advance (b := 602) (by decide) (by decide) (w602 z).2.1 (by decide) (seed (h := 621) (Profile.pathBad 0 [789] (by decide +kernel)) (by decide))
  exact extend (b := 602) (w602 z).2.2 lo hi (by decide)

theorem w604 (z : Premises) : Frame 604 356 201 187 := by
  have lo : Wall 604 356 201 := carry (b := 603) (D := 355) (by decide) (by decide) (by decide) (w603 z).1
  have hi : Wall 604 357 187 := advance (b := 603) (by decide) (by decide) (weaken (E := 357) (w603 z).2.1 (by decide)) (by decide) (seed (h := 619) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 603) (w603 z).2.2 lo hi (by decide)

theorem w605 (z : Premises) : Frame 605 356 202 191 := by
  have lo : Wall 605 356 202 := advance (b := 604) (by decide) (by decide) (w604 z).1 (by decide) (seed (h := 651) (z.2.1.2.2.1.1.2.2.2) (by decide))
  have hi : Wall 605 357 191 := advance (b := 604) (by decide) (by decide) (w604 z).2.1 (by decide) (seed (h := 628) (Profile.pathBad 0 [794] (by decide +kernel)) (by decide))
  exact extend (b := 604) (w604 z).2.2 lo hi (by decide)

theorem w606 (z : Premises) : Frame 606 357 202 190 := by
  have lo : Wall 606 357 202 := carry (b := 605) (D := 356) (by decide) (by decide) (by decide) (w605 z).1
  have hi : Wall 606 358 190 := advance (b := 605) (by decide) (by decide) (weaken (E := 358) (w605 z).2.1 (by decide)) (by decide) (seed (h := 626) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 605) (w605 z).2.2 lo hi (by decide)

theorem w607 (z : Premises) : Frame 607 358 195 189 := by
  have lo : Wall 607 358 195 := advance (b := 606) (by decide) (by decide) (w606 z).2.1 (by decide) (seed (h := 637) (Profile.pathBad 0 [800] (by decide +kernel)) (by decide))
  have hi : Wall 607 359 189 := advance (b := 606) (by decide) (by decide) (weaken (E := 359) (w606 z).2.1 (by decide)) (by decide) (seed (h := 624) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 606) (w606 z).2.2 lo hi (by decide)

theorem w608 (z : Premises) : Frame 608 358 203 189 := by
  have lo : Wall 608 358 203 := advance (b := 607) (by decide) (by decide) (w607 z).1 (by decide) (seed (h := 654) (z.2.1.2.2.1.2.1.1) (by decide))
  have hi : Wall 608 359 189 := advance (b := 607) (by decide) (by decide) (w607 z).2.1 (by decide) (seed (h := 625) (Profile.pathBad 0 [795] (by decide +kernel)) (by decide))
  exact extend (b := 607) (w607 z).2.2 lo hi (by decide)

theorem w609 (z : Premises) : Frame 609 359 201 188 := by
  have lo : Wall 609 359 201 := advance (b := 608) (by decide) (by decide) (w608 z).2.1 (by decide) (seed (h := 650) (Profile.pathBad 0 [808, 806] (by decide +kernel)) (by decide))
  have hi : Wall 609 360 188 := advance (b := 608) (by decide) (by decide) (weaken (E := 360) (w608 z).2.1 (by decide)) (by decide) (seed (h := 623) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 608) (w608 z).2.2 lo hi (by decide)

theorem w610 (z : Premises) : Frame 610 359 204 192 := by
  have lo : Wall 610 359 204 := advance (b := 609) (by decide) (by decide) (w609 z).1 (by decide) (seed (h := 657) (z.2.1.2.2.1.2.1.2.1) (by decide))
  have hi : Wall 610 360 192 := advance (b := 609) (by decide) (by decide) (w609 z).2.1 (by decide) (seed (h := 632) (Profile.pathBad 0 [800] (by decide +kernel)) (by decide))
  exact extend (b := 609) (w609 z).2.2 lo hi (by decide)

theorem w611 (z : Premises) : Frame 611 360 204 191 := by
  have lo : Wall 611 360 204 := carry (b := 610) (D := 359) (by decide) (by decide) (by decide) (w610 z).1
  have hi : Wall 611 361 191 := advance (b := 610) (by decide) (by decide) (weaken (E := 361) (w610 z).2.1 (by decide)) (by decide) (seed (h := 630) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 610) (w610 z).2.2 lo hi (by decide)

theorem w612 (z : Premises) : Frame 612 360 207 195 := by
  have lo : Wall 612 360 207 := advance (b := 611) (by decide) (by decide) (w611 z).1 (by decide) (seed (h := 664) (z.2.1.2.2.1.2.1.2.2) (by decide))
  have hi : Wall 612 361 195 := advance (b := 611) (by decide) (by decide) (w611 z).2.1 (by decide) (seed (h := 639) (Profile.pathBad 0 [805] (by decide +kernel)) (by decide))
  exact extend (b := 611) (w611 z).2.2 lo hi (by decide)

theorem w613 (z : Premises) : Frame 613 361 207 194 := by
  have lo : Wall 613 361 207 := carry (b := 612) (D := 360) (by decide) (by decide) (by decide) (w612 z).1
  have hi : Wall 613 362 194 := advance (b := 612) (by decide) (by decide) (weaken (E := 362) (w612 z).2.1 (by decide)) (by decide) (seed (h := 637) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 612) (w612 z).2.2 lo hi (by decide)

theorem w614 (z : Premises) : Frame 614 362 200 193 := by
  have lo : Wall 614 362 200 := advance (b := 613) (by decide) (by decide) (w613 z).2.1 (by decide) (seed (h := 650) (Profile.pathBad 0 [812] (by decide +kernel)) (by decide))
  have hi : Wall 614 363 193 := advance (b := 613) (by decide) (by decide) (weaken (E := 363) (w613 z).2.1 (by decide)) (by decide) (seed (h := 635) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 613) (w613 z).2.2 lo hi (by decide)

theorem w615 (z : Premises) : Frame 615 362 205 192 := by
  have lo : Wall 615 362 205 := advance (b := 614) (by decide) (by decide) (w614 z).1 (by decide) (seed (h := 661) (z.2.1.2.2.1.2.2.1) (by decide))
  have hi : Wall 615 363 192 := advance (b := 614) (by decide) (by decide) (w614 z).2.1 (by decide) (seed (h := 634) (Profile.pathBad 0 [805] (by decide +kernel)) (by decide))
  exact extend (b := 614) (w614 z).2.2 lo hi (by decide)

theorem w616 (z : Premises) : Frame 616 363 205 191 := by
  have lo : Wall 616 363 205 := carry (b := 615) (D := 362) (by decide) (by decide) (by decide) (w615 z).1
  have hi : Wall 616 364 191 := advance (b := 615) (by decide) (by decide) (weaken (E := 364) (w615 z).2.1 (by decide)) (by decide) (seed (h := 632) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 615) (w615 z).2.2 lo hi (by decide)

theorem w617 (z : Premises) : Frame 617 363 206 195 := by
  have lo : Wall 617 363 206 := advance (b := 616) (by decide) (by decide) (w616 z).1 (by decide) (seed (h := 664) (z.2.1.2.2.1.2.2.2.1) (by decide))
  have hi : Wall 617 364 195 := advance (b := 616) (by decide) (by decide) (w616 z).2.1 (by decide) (seed (h := 641) (Profile.pathBad 0 [810] (by decide +kernel)) (by decide))
  exact extend (b := 616) (w616 z).2.2 lo hi (by decide)

theorem w618 (z : Premises) : Frame 618 364 206 194 := by
  have lo : Wall 618 364 206 := carry (b := 617) (D := 363) (by decide) (by decide) (by decide) (w617 z).1
  have hi : Wall 618 365 194 := advance (b := 617) (by decide) (by decide) (weaken (E := 365) (w617 z).2.1 (by decide)) (by decide) (seed (h := 639) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 617) (w617 z).2.2 lo hi (by decide)

theorem w619 (z : Premises) : Frame 619 365 199 193 := by
  have lo : Wall 619 365 199 := advance (b := 618) (by decide) (by decide) (w618 z).2.1 (by decide) (seed (h := 650) (Profile.pathBad 0 [816] (by decide +kernel)) (by decide))
  have hi : Wall 619 366 193 := advance (b := 618) (by decide) (by decide) (weaken (E := 366) (w618 z).2.1 (by decide)) (by decide) (seed (h := 637) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 618) (w618 z).2.2 lo hi (by decide)

theorem w620 (z : Premises) : Frame 620 365 207 193 := by
  have lo : Wall 620 365 207 := advance (b := 619) (by decide) (by decide) (w619 z).1 (by decide) (seed (h := 667) (z.2.1.2.2.1.2.2.2.2) (by decide))
  have hi : Wall 620 366 193 := advance (b := 619) (by decide) (by decide) (w619 z).2.1 (by decide) (seed (h := 638) (Profile.pathBad 0 [811] (by decide +kernel)) (by decide))
  exact extend (b := 619) (w619 z).2.2 lo hi (by decide)

theorem w621 (z : Premises) : Frame 621 366 207 192 := by
  have lo : Wall 621 366 207 := carry (b := 620) (D := 365) (by decide) (by decide) (by decide) (w620 z).1
  have hi : Wall 621 367 192 := advance (b := 620) (by decide) (by decide) (weaken (E := 367) (w620 z).2.1 (by decide)) (by decide) (seed (h := 636) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 620) (w620 z).2.2 lo hi (by decide)

theorem w622 (z : Premises) : Frame 622 366 208 196 := by
  have lo : Wall 622 366 208 := advance (b := 621) (by decide) (by decide) (w621 z).1 (by decide) (seed (h := 670) (z.2.1.2.2.2.1.1.1) (by decide))
  have hi : Wall 622 367 196 := advance (b := 621) (by decide) (by decide) (w621 z).2.1 (by decide) (seed (h := 645) (Profile.pathBad 0 [816] (by decide +kernel)) (by decide))
  exact extend (b := 621) (w621 z).2.2 lo hi (by decide)

theorem w623 (z : Premises) : Frame 623 367 208 195 := by
  have lo : Wall 623 367 208 := carry (b := 622) (D := 366) (by decide) (by decide) (by decide) (w622 z).1
  have hi : Wall 623 368 195 := advance (b := 622) (by decide) (by decide) (weaken (E := 368) (w622 z).2.1 (by decide)) (by decide) (seed (h := 643) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 622) (w622 z).2.2 lo hi (by decide)

theorem w624 (z : Premises) : Frame 624 368 200 194 := by
  have lo : Wall 624 368 200 := advance (b := 623) (by decide) (by decide) (w623 z).2.1 (by decide) (seed (h := 654) (Profile.pathBad 0 [822] (by decide +kernel)) (by decide))
  have hi : Wall 624 369 194 := advance (b := 623) (by decide) (by decide) (weaken (E := 369) (w623 z).2.1 (by decide)) (by decide) (seed (h := 641) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 623) (w623 z).2.2 lo hi (by decide)

theorem w625 (z : Premises) : Frame 625 368 209 194 := by
  have lo : Wall 625 368 209 := advance (b := 624) (by decide) (by decide) (w624 z).1 (by decide) (seed (h := 673) (z.2.1.2.2.2.1.1.2) (by decide))
  have hi : Wall 625 369 194 := advance (b := 624) (by decide) (by decide) (w624 z).2.1 (by decide) (seed (h := 642) (Profile.pathBad 0 [817] (by decide +kernel)) (by decide))
  exact extend (b := 624) (w624 z).2.2 lo hi (by decide)

theorem w626 (z : Premises) : Frame 626 369 205 193 := by
  have lo : Wall 626 369 205 := advance (b := 625) (by decide) (by decide) (w625 z).2.1 (by decide) (seed (h := 665) (Profile.pathBad 0 [829, 827] (by decide +kernel)) (by decide))
  have hi : Wall 626 370 193 := advance (b := 625) (by decide) (by decide) (weaken (E := 370) (w625 z).2.1 (by decide)) (by decide) (seed (h := 640) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 625) (w625 z).2.2 lo hi (by decide)

theorem w627 (z : Premises) : Frame 627 369 210 196 := by
  have lo : Wall 627 369 210 := advance (b := 626) (by decide) (by decide) (w626 z).1 (by decide) (seed (h := 676) (z.2.1.2.2.2.1.2.1) (by decide))
  have hi : Wall 627 370 196 := advance (b := 626) (by decide) (by decide) (w626 z).2.1 (by decide) (seed (h := 647) (Profile.pathBad 0 [821] (by decide +kernel)) (by decide))
  exact extend (b := 626) (w626 z).2.2 lo hi (by decide)

theorem w628 (z : Premises) : Frame 628 370 210 195 := by
  have lo : Wall 628 370 210 := carry (b := 627) (D := 369) (by decide) (by decide) (by decide) (w627 z).1
  have hi : Wall 628 371 195 := advance (b := 627) (by decide) (by decide) (weaken (E := 371) (w627 z).2.1 (by decide)) (by decide) (seed (h := 645) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 627) (w627 z).2.2 lo hi (by decide)

theorem w629 (z : Premises) : Frame 629 370 213 200 := by
  have lo : Wall 629 370 213 := advance (b := 628) (by decide) (by decide) (w628 z).1 (by decide) (seed (h := 683) (z.2.1.2.2.2.1.2.2.1) (by decide))
  have hi : Wall 629 371 200 := advance (b := 628) (by decide) (by decide) (w628 z).2.1 (by decide) (seed (h := 656) (Profile.pathBad 0 [827] (by decide +kernel)) (by decide))
  exact extend (b := 628) (w628 z).2.2 lo hi (by decide)

theorem w630 (z : Premises) : Frame 630 371 213 199 := by
  have lo : Wall 630 371 213 := carry (b := 629) (D := 370) (by decide) (by decide) (by decide) (w629 z).1
  have hi : Wall 630 372 199 := advance (b := 629) (by decide) (by decide) (weaken (E := 372) (w629 z).2.1 (by decide)) (by decide) (seed (h := 654) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 629) (w629 z).2.2 lo hi (by decide)

theorem w631 (z : Premises) : Frame 631 372 204 198 := by
  have lo : Wall 631 372 204 := advance (b := 630) (by decide) (by decide) (w630 z).2.1 (by decide) (seed (h := 665) (Profile.pathBad 0 [833] (by decide +kernel)) (by decide))
  have hi : Wall 631 373 198 := advance (b := 630) (by decide) (by decide) (weaken (E := 373) (w630 z).2.1 (by decide)) (by decide) (seed (h := 652) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 630) (w630 z).2.2 lo hi (by decide)

theorem w632 (z : Premises) : Frame 632 372 211 197 := by
  have lo : Wall 632 372 211 := advance (b := 631) (by decide) (by decide) (w631 z).1 (by decide) (seed (h := 680) (z.2.1.2.2.2.1.2.2.2) (by decide))
  have hi : Wall 632 373 197 := advance (b := 631) (by decide) (by decide) (w631 z).2.1 (by decide) (seed (h := 651) (Profile.pathBad 0 [827] (by decide +kernel)) (by decide))
  exact extend (b := 631) (w631 z).2.2 lo hi (by decide)

theorem w633 (z : Premises) : Frame 633 373 211 196 := by
  have lo : Wall 633 373 211 := carry (b := 632) (D := 372) (by decide) (by decide) (by decide) (w632 z).1
  have hi : Wall 633 374 196 := advance (b := 632) (by decide) (by decide) (weaken (E := 374) (w632 z).2.1 (by decide)) (by decide) (seed (h := 649) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 632) (w632 z).2.2 lo hi (by decide)

theorem w634 (z : Premises) : Frame 634 373 212 200 := by
  have lo : Wall 634 373 212 := advance (b := 633) (by decide) (by decide) (w633 z).1 (by decide) (seed (h := 683) (z.2.1.2.2.2.2.1.1) (by decide))
  have hi : Wall 634 374 200 := advance (b := 633) (by decide) (by decide) (w633 z).2.1 (by decide) (seed (h := 658) (Profile.pathBad 0 [832] (by decide +kernel)) (by decide))
  exact extend (b := 633) (w633 z).2.2 lo hi (by decide)

theorem w635 (z : Premises) : Frame 635 374 212 199 := by
  have lo : Wall 635 374 212 := carry (b := 634) (D := 373) (by decide) (by decide) (by decide) (w634 z).1
  have hi : Wall 635 375 199 := advance (b := 634) (by decide) (by decide) (weaken (E := 375) (w634 z).2.1 (by decide)) (by decide) (seed (h := 656) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 634) (w634 z).2.2 lo hi (by decide)

theorem w636 (z : Premises) : Frame 636 375 204 198 := by
  have lo : Wall 636 375 204 := advance (b := 635) (by decide) (by decide) (w635 z).2.1 (by decide) (seed (h := 667) (Profile.pathBad 0 [838] (by decide +kernel)) (by decide))
  have hi : Wall 636 376 198 := advance (b := 635) (by decide) (by decide) (weaken (E := 376) (w635 z).2.1 (by decide)) (by decide) (seed (h := 654) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 635) (w635 z).2.2 lo hi (by decide)

theorem w637 (z : Premises) : Frame 637 375 213 198 := by
  have lo : Wall 637 375 213 := advance (b := 636) (by decide) (by decide) (w636 z).1 (by decide) (seed (h := 686) (z.2.1.2.2.2.2.1.2.1) (by decide))
  have hi : Wall 637 376 198 := advance (b := 636) (by decide) (by decide) (w636 z).2.1 (by decide) (seed (h := 655) (Profile.pathBad 0 [833] (by decide +kernel)) (by decide))
  exact extend (b := 636) (w636 z).2.2 lo hi (by decide)

theorem w638 (z : Premises) : Frame 638 376 211 197 := by
  have lo : Wall 638 376 211 := advance (b := 637) (by decide) (by decide) (w637 z).2.1 (by decide) (seed (h := 682) (Profile.pathBad 0 [847, 845] (by decide +kernel)) (by decide))
  have hi : Wall 638 377 197 := advance (b := 637) (by decide) (by decide) (weaken (E := 377) (w637 z).2.1 (by decide)) (by decide) (seed (h := 653) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 637) (w637 z).2.2 lo hi (by decide)

theorem w639 (z : Premises) : Frame 639 376 214 201 := by
  have lo : Wall 639 376 214 := advance (b := 638) (by decide) (by decide) (w638 z).1 (by decide) (seed (h := 689) (z.2.1.2.2.2.2.1.2.2) (by decide))
  have hi : Wall 639 377 201 := advance (b := 638) (by decide) (by decide) (w638 z).2.1 (by decide) (seed (h := 662) (Profile.pathBad 0 [838] (by decide +kernel)) (by decide))
  exact extend (b := 638) (w638 z).2.2 lo hi (by decide)

theorem w640 (z : Premises) : Frame 640 377 214 200 := by
  have lo : Wall 640 377 214 := carry (b := 639) (D := 376) (by decide) (by decide) (by decide) (w639 z).1
  have hi : Wall 640 378 200 := advance (b := 639) (by decide) (by decide) (weaken (E := 378) (w639 z).2.1 (by decide)) (by decide) (seed (h := 660) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 639) (w639 z).2.2 lo hi (by decide)

theorem w641 (z : Premises) : Frame 641 378 204 199 := by
  have lo : Wall 641 378 204 := advance (b := 640) (by decide) (by decide) (w640 z).2.1 (by decide) (seed (h := 669) (Profile.pathBad 0 [843] (by decide +kernel)) (by decide))
  have hi : Wall 641 379 199 := advance (b := 640) (by decide) (by decide) (weaken (E := 379) (w640 z).2.1 (by decide)) (by decide) (seed (h := 658) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 640) (w640 z).2.2 lo hi (by decide)

theorem w642 (z : Premises) : Frame 642 378 214 199 := by
  have lo : Wall 642 378 214 := advance (b := 641) (by decide) (by decide) (w641 z).1 (by decide) (seed (h := 690) (z.2.1.2.2.2.2.2.1) (by decide))
  have hi : Wall 642 379 199 := advance (b := 641) (by decide) (by decide) (w641 z).2.1 (by decide) (seed (h := 659) (Profile.pathBad 0 [839] (by decide +kernel)) (by decide))
  exact extend (b := 641) (w641 z).2.2 lo hi (by decide)

theorem w643 (z : Premises) : Frame 643 379 209 198 := by
  have lo : Wall 643 379 209 := advance (b := 642) (by decide) (by decide) (w642 z).2.1 (by decide) (seed (h := 680) (Profile.pathBad 0 [850] (by decide +kernel)) (by decide))
  have hi : Wall 643 380 198 := advance (b := 642) (by decide) (by decide) (weaken (E := 380) (w642 z).2.1 (by decide)) (by decide) (seed (h := 657) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 642) (w642 z).2.2 lo hi (by decide)

theorem w644 (z : Premises) : Frame 644 379 215 201 := by
  have lo : Wall 644 379 215 := advance (b := 643) (by decide) (by decide) (w643 z).1 (by decide) (seed (h := 693) (z.2.1.2.2.2.2.2.2.1) (by decide))
  have hi : Wall 644 380 201 := advance (b := 643) (by decide) (by decide) (w643 z).2.1 (by decide) (seed (h := 664) (Profile.pathBad 0 [843] (by decide +kernel)) (by decide))
  exact extend (b := 643) (w643 z).2.2 lo hi (by decide)

theorem w645 (z : Premises) : Frame 645 380 215 200 := by
  have lo : Wall 645 380 215 := carry (b := 644) (D := 379) (by decide) (by decide) (by decide) (w644 z).1
  have hi : Wall 645 381 200 := advance (b := 644) (by decide) (by decide) (weaken (E := 381) (w644 z).2.1 (by decide)) (by decide) (seed (h := 662) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 644) (w644 z).2.2 lo hi (by decide)

theorem w646 (z : Premises) : Frame 646 380 216 205 := by
  have lo : Wall 646 380 216 := advance (b := 645) (by decide) (by decide) (w645 z).1 (by decide) (seed (h := 696) (z.2.1.2.2.2.2.2.2.2) (by decide))
  have hi : Wall 646 381 205 := advance (b := 645) (by decide) (by decide) (w645 z).2.1 (by decide) (seed (h := 673) (Profile.pathBad 0 [849] (by decide +kernel)) (by decide))
  exact extend (b := 645) (w645 z).2.2 lo hi (by decide)

theorem w647 (z : Premises) : Frame 647 381 216 204 := by
  have lo : Wall 647 381 216 := carry (b := 646) (D := 380) (by decide) (by decide) (by decide) (w646 z).1
  have hi : Wall 647 382 204 := advance (b := 646) (by decide) (by decide) (weaken (E := 382) (w646 z).2.1 (by decide)) (by decide) (seed (h := 671) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 646) (w646 z).2.2 lo hi (by decide)

theorem w648 (z : Premises) : Frame 648 382 209 203 := by
  have lo : Wall 648 382 209 := advance (b := 647) (by decide) (by decide) (w647 z).2.1 (by decide) (seed (h := 682) (Profile.pathBad 0 [855] (by decide +kernel)) (by decide))
  have hi : Wall 648 383 203 := advance (b := 647) (by decide) (by decide) (weaken (E := 383) (w647 z).2.1 (by decide)) (by decide) (seed (h := 669) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 647) (w647 z).2.2 lo hi (by decide)

theorem w649 (z : Premises) : Frame 649 382 216 202 := by
  have lo : Wall 649 382 216 := advance (b := 648) (by decide) (by decide) (w648 z).1 (by decide) (seed (h := 697) (z.2.2.1.1.1.1.1.1) (by decide))
  have hi : Wall 649 383 202 := advance (b := 648) (by decide) (by decide) (w648 z).2.1 (by decide) (seed (h := 668) (Profile.pathBad 0 [849] (by decide +kernel)) (by decide))
  exact extend (b := 648) (w648 z).2.2 lo hi (by decide)

theorem w650 (z : Premises) : Frame 650 383 216 201 := by
  have lo : Wall 650 383 216 := carry (b := 649) (D := 382) (by decide) (by decide) (by decide) (w649 z).1
  have hi : Wall 650 384 201 := advance (b := 649) (by decide) (by decide) (weaken (E := 384) (w649 z).2.1 (by decide)) (by decide) (seed (h := 666) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 649) (w649 z).2.2 lo hi (by decide)

theorem w651 (z : Premises) : Frame 651 383 217 205 := by
  have lo : Wall 651 383 217 := advance (b := 650) (by decide) (by decide) (w650 z).1 (by decide) (seed (h := 700) (z.2.2.1.1.1.1.1.2) (by decide))
  have hi : Wall 651 384 205 := advance (b := 650) (by decide) (by decide) (w650 z).2.1 (by decide) (seed (h := 675) (Profile.pathBad 0 [854] (by decide +kernel)) (by decide))
  exact extend (b := 650) (w650 z).2.2 lo hi (by decide)

theorem w652 (z : Premises) : Frame 652 384 217 204 := by
  have lo : Wall 652 384 217 := carry (b := 651) (D := 383) (by decide) (by decide) (by decide) (w651 z).1
  have hi : Wall 652 385 204 := advance (b := 651) (by decide) (by decide) (weaken (E := 385) (w651 z).2.1 (by decide)) (by decide) (seed (h := 673) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 651) (w651 z).2.2 lo hi (by decide)

theorem w653 (z : Premises) : Frame 653 385 209 203 := by
  have lo : Wall 653 385 209 := advance (b := 652) (by decide) (by decide) (w652 z).2.1 (by decide) (seed (h := 684) (Profile.pathBad 0 [860] (by decide +kernel)) (by decide))
  have hi : Wall 653 386 203 := advance (b := 652) (by decide) (by decide) (weaken (E := 386) (w652 z).2.1 (by decide)) (by decide) (seed (h := 671) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 652) (w652 z).2.2 lo hi (by decide)

theorem w654 (z : Premises) : Frame 654 385 218 203 := by
  have lo : Wall 654 385 218 := advance (b := 653) (by decide) (by decide) (w653 z).1 (by decide) (seed (h := 703) (z.2.2.1.1.1.1.2.1) (by decide))
  have hi : Wall 654 386 203 := advance (b := 653) (by decide) (by decide) (w653 z).2.1 (by decide) (seed (h := 672) (Profile.pathBad 0 [855] (by decide +kernel)) (by decide))
  exact extend (b := 653) (w653 z).2.2 lo hi (by decide)

theorem w655 (z : Premises) : Frame 655 386 214 202 := by
  have lo : Wall 655 386 214 := advance (b := 654) (by decide) (by decide) (w654 z).2.1 (by decide) (seed (h := 695) (Profile.pathBad 0 [867, 865] (by decide +kernel)) (by decide))
  have hi : Wall 655 387 202 := advance (b := 654) (by decide) (by decide) (weaken (E := 387) (w654 z).2.1 (by decide)) (by decide) (seed (h := 670) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 654) (w654 z).2.2 lo hi (by decide)

theorem w656 (z : Premises) : Frame 656 386 219 206 := by
  have lo : Wall 656 386 219 := advance (b := 655) (by decide) (by decide) (w655 z).1 (by decide) (seed (h := 706) (z.2.2.1.1.1.1.2.2.1) (by decide))
  have hi : Wall 656 387 206 := advance (b := 655) (by decide) (by decide) (w655 z).2.1 (by decide) (seed (h := 679) (Profile.pathBad 0 [860] (by decide +kernel)) (by decide))
  exact extend (b := 655) (w655 z).2.2 lo hi (by decide)

theorem w657 (z : Premises) : Frame 657 387 219 205 := by
  have lo : Wall 657 387 219 := carry (b := 656) (D := 386) (by decide) (by decide) (by decide) (w656 z).1
  have hi : Wall 657 388 205 := advance (b := 656) (by decide) (by decide) (weaken (E := 388) (w656 z).2.1 (by decide)) (by decide) (seed (h := 677) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 656) (w656 z).2.2 lo hi (by decide)

theorem w658 (z : Premises) : Frame 658 388 209 204 := by
  have lo : Wall 658 388 209 := advance (b := 657) (by decide) (by decide) (w657 z).2.1 (by decide) (seed (h := 686) (Profile.pathBad 0 [865] (by decide +kernel)) (by decide))
  have hi : Wall 658 389 204 := advance (b := 657) (by decide) (by decide) (weaken (E := 389) (w657 z).2.1 (by decide)) (by decide) (seed (h := 675) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 657) (w657 z).2.2 lo hi (by decide)

theorem w659 (z : Premises) : Frame 659 388 219 204 := by
  have lo : Wall 659 388 219 := advance (b := 658) (by decide) (by decide) (w658 z).1 (by decide) (seed (h := 707) (z.2.2.1.1.1.1.2.2.2) (by decide))
  have hi : Wall 659 389 204 := advance (b := 658) (by decide) (by decide) (w658 z).2.1 (by decide) (seed (h := 676) (Profile.pathBad 0 [861] (by decide +kernel)) (by decide))
  exact extend (b := 658) (w658 z).2.2 lo hi (by decide)

theorem w660 (z : Premises) : Frame 660 389 214 203 := by
  have lo : Wall 660 389 214 := advance (b := 659) (by decide) (by decide) (w659 z).2.1 (by decide) (seed (h := 697) (Profile.pathBad 0 [872] (by decide +kernel)) (by decide))
  have hi : Wall 660 390 203 := advance (b := 659) (by decide) (by decide) (weaken (E := 390) (w659 z).2.1 (by decide)) (by decide) (seed (h := 674) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 659) (w659 z).2.2 lo hi (by decide)

theorem w661 (z : Premises) : Frame 661 389 220 206 := by
  have lo : Wall 661 389 220 := advance (b := 660) (by decide) (by decide) (w660 z).1 (by decide) (seed (h := 710) (z.2.2.1.1.1.2.1.1) (by decide))
  have hi : Wall 661 390 206 := advance (b := 660) (by decide) (by decide) (w660 z).2.1 (by decide) (seed (h := 681) (Profile.pathBad 0 [865] (by decide +kernel)) (by decide))
  exact extend (b := 660) (w660 z).2.2 lo hi (by decide)

theorem w662 (z : Premises) : Frame 662 390 220 205 := by
  have lo : Wall 662 390 220 := carry (b := 661) (D := 389) (by decide) (by decide) (by decide) (w661 z).1
  have hi : Wall 662 391 205 := advance (b := 661) (by decide) (by decide) (weaken (E := 391) (w661 z).2.1 (by decide)) (by decide) (seed (h := 679) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 661) (w661 z).2.2 lo hi (by decide)

theorem w663 (z : Premises) : Frame 663 390 221 210 := by
  have lo : Wall 663 390 221 := advance (b := 662) (by decide) (by decide) (w662 z).1 (by decide) (seed (h := 713) (z.2.2.1.1.1.2.1.2) (by decide))
  have hi : Wall 663 391 210 := advance (b := 662) (by decide) (by decide) (w662 z).2.1 (by decide) (seed (h := 690) (Profile.pathBad 0 [871] (by decide +kernel)) (by decide))
  exact extend (b := 662) (w662 z).2.2 lo hi (by decide)

theorem w664 (z : Premises) : Frame 664 391 221 209 := by
  have lo : Wall 664 391 221 := carry (b := 663) (D := 390) (by decide) (by decide) (by decide) (w663 z).1
  have hi : Wall 664 392 209 := advance (b := 663) (by decide) (by decide) (weaken (E := 392) (w663 z).2.1 (by decide)) (by decide) (seed (h := 688) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 663) (w663 z).2.2 lo hi (by decide)

theorem w665 (z : Premises) : Frame 665 392 214 208 := by
  have lo : Wall 665 392 214 := advance (b := 664) (by decide) (by decide) (w664 z).2.1 (by decide) (seed (h := 699) (Profile.pathBad 0 [877] (by decide +kernel)) (by decide))
  have hi : Wall 665 393 208 := advance (b := 664) (by decide) (by decide) (weaken (E := 393) (w664 z).2.1 (by decide)) (by decide) (seed (h := 686) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 664) (w664 z).2.2 lo hi (by decide)

theorem w666 (z : Premises) : Frame 666 392 222 207 := by
  have lo : Wall 666 392 222 := advance (b := 665) (by decide) (by decide) (w665 z).1 (by decide) (seed (h := 716) (z.2.2.1.1.1.2.2.1) (by decide))
  have hi : Wall 666 393 207 := advance (b := 665) (by decide) (by decide) (w665 z).2.1 (by decide) (seed (h := 685) (Profile.pathBad 0 [871] (by decide +kernel)) (by decide))
  exact extend (b := 665) (w665 z).2.2 lo hi (by decide)

theorem w667 (z : Premises) : Frame 667 393 220 206 := by
  have lo : Wall 667 393 220 := advance (b := 666) (by decide) (by decide) (w666 z).2.1 (by decide) (seed (h := 712) (Profile.pathBad 0 [885, 883] (by decide +kernel)) (by decide))
  have hi : Wall 667 394 206 := advance (b := 666) (by decide) (by decide) (weaken (E := 394) (w666 z).2.1 (by decide)) (by decide) (seed (h := 683) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 666) (w666 z).2.2 lo hi (by decide)

theorem w668 (z : Premises) : Frame 668 393 223 210 := by
  have lo : Wall 668 393 223 := advance (b := 667) (by decide) (by decide) (w667 z).1 (by decide) (seed (h := 719) (z.2.2.1.1.1.2.2.2.1) (by decide))
  have hi : Wall 668 394 210 := advance (b := 667) (by decide) (by decide) (w667 z).2.1 (by decide) (seed (h := 692) (Profile.pathBad 0 [876] (by decide +kernel)) (by decide))
  exact extend (b := 667) (w667 z).2.2 lo hi (by decide)

theorem w669 (z : Premises) : Frame 669 394 223 209 := by
  have lo : Wall 669 394 223 := carry (b := 668) (D := 393) (by decide) (by decide) (by decide) (w668 z).1
  have hi : Wall 669 395 209 := advance (b := 668) (by decide) (by decide) (weaken (E := 395) (w668 z).2.1 (by decide)) (by decide) (seed (h := 690) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 668) (w668 z).2.2 lo hi (by decide)

theorem w670 (z : Premises) : Frame 670 395 214 208 := by
  have lo : Wall 670 395 214 := advance (b := 669) (by decide) (by decide) (w669 z).2.1 (by decide) (seed (h := 701) (Profile.pathBad 0 [882] (by decide +kernel)) (by decide))
  have hi : Wall 670 396 208 := advance (b := 669) (by decide) (by decide) (weaken (E := 396) (w669 z).2.1 (by decide)) (by decide) (seed (h := 688) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 669) (w669 z).2.2 lo hi (by decide)

theorem w671 (z : Premises) : Frame 671 395 223 208 := by
  have lo : Wall 671 395 223 := advance (b := 670) (by decide) (by decide) (w670 z).1 (by decide) (seed (h := 720) (z.2.2.1.1.1.2.2.2.2) (by decide))
  have hi : Wall 671 396 208 := advance (b := 670) (by decide) (by decide) (w670 z).2.1 (by decide) (seed (h := 689) (Profile.pathBad 0 [877] (by decide +kernel)) (by decide))
  exact extend (b := 670) (w670 z).2.2 lo hi (by decide)

theorem w672 (z : Premises) : Frame 672 396 219 207 := by
  have lo : Wall 672 396 219 := advance (b := 671) (by decide) (by decide) (w671 z).2.1 (by decide) (seed (h := 712) (Profile.pathBad 0 [889] (by decide +kernel)) (by decide))
  have hi : Wall 672 397 207 := advance (b := 671) (by decide) (by decide) (weaken (E := 397) (w671 z).2.1 (by decide)) (by decide) (seed (h := 687) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 671) (w671 z).2.2 lo hi (by decide)

theorem w673 (z : Premises) : Frame 673 396 225 211 := by
  have lo : Wall 673 396 225 := advance (b := 672) (by decide) (by decide) (w672 z).1 (by decide) (seed (h := 725) (z.2.2.1.1.2.1.1.1) (by decide))
  have hi : Wall 673 397 211 := advance (b := 672) (by decide) (by decide) (w672 z).2.1 (by decide) (seed (h := 696) (Profile.pathBad 0 [882] (by decide +kernel)) (by decide))
  exact extend (b := 672) (w672 z).2.2 lo hi (by decide)

theorem w674 (z : Premises) : Frame 674 397 225 210 := by
  have lo : Wall 674 397 225 := carry (b := 673) (D := 396) (by decide) (by decide) (by decide) (w673 z).1
  have hi : Wall 674 398 210 := advance (b := 673) (by decide) (by decide) (weaken (E := 398) (w673 z).2.1 (by decide)) (by decide) (seed (h := 694) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 673) (w673 z).2.2 lo hi (by decide)

theorem w675 (z : Premises) : Frame 675 398 214 209 := by
  have lo : Wall 675 398 214 := advance (b := 674) (by decide) (by decide) (w674 z).2.1 (by decide) (seed (h := 703) (Profile.pathBad 0 [887] (by decide +kernel)) (by decide))
  have hi : Wall 675 399 209 := advance (b := 674) (by decide) (by decide) (weaken (E := 399) (w674 z).2.1 (by decide)) (by decide) (seed (h := 692) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 674) (w674 z).2.2 lo hi (by decide)

theorem w676 (z : Premises) : Frame 676 398 225 209 := by
  have lo : Wall 676 398 225 := advance (b := 675) (by decide) (by decide) (w675 z).1 (by decide) (seed (h := 726) (z.2.2.1.1.2.1.1.2) (by decide))
  have hi : Wall 676 399 209 := advance (b := 675) (by decide) (by decide) (w675 z).2.1 (by decide) (seed (h := 693) (Profile.pathBad 0 [883] (by decide +kernel)) (by decide))
  exact extend (b := 675) (w675 z).2.2 lo hi (by decide)

theorem w677 (z : Premises) : Frame 677 399 218 208 := by
  have lo : Wall 677 399 218 := advance (b := 676) (by decide) (by decide) (w676 z).2.1 (by decide) (seed (h := 712) (Profile.pathBad 0 [893] (by decide +kernel)) (by decide))
  have hi : Wall 677 400 208 := advance (b := 676) (by decide) (by decide) (weaken (E := 400) (w676 z).2.1 (by decide)) (by decide) (seed (h := 691) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 676) (w676 z).2.2 lo hi (by decide)

theorem w678 (z : Premises) : Frame 678 399 226 211 := by
  have lo : Wall 678 399 226 := advance (b := 677) (by decide) (by decide) (w677 z).1 (by decide) (seed (h := 729) (z.2.2.1.1.2.1.2.1) (by decide))
  have hi : Wall 678 400 211 := advance (b := 677) (by decide) (by decide) (w677 z).2.1 (by decide) (seed (h := 698) (Profile.pathBad 0 [887] (by decide +kernel)) (by decide))
  exact extend (b := 677) (w677 z).2.2 lo hi (by decide)

theorem w679 (z : Premises) : Frame 679 400 226 210 := by
  have lo : Wall 679 400 226 := carry (b := 678) (D := 399) (by decide) (by decide) (by decide) (w678 z).1
  have hi : Wall 679 401 210 := advance (b := 678) (by decide) (by decide) (weaken (E := 401) (w678 z).2.1 (by decide)) (by decide) (seed (h := 696) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 678) (w678 z).2.2 lo hi (by decide)

theorem w680 (z : Premises) : Frame 680 400 227 215 := by
  have lo : Wall 680 400 227 := advance (b := 679) (by decide) (by decide) (w679 z).1 (by decide) (seed (h := 732) (z.2.2.1.1.2.1.2.2.1) (by decide))
  have hi : Wall 680 401 215 := advance (b := 679) (by decide) (by decide) (w679 z).2.1 (by decide) (seed (h := 707) (Profile.pathBad 0 [893] (by decide +kernel)) (by decide))
  exact extend (b := 679) (w679 z).2.2 lo hi (by decide)

theorem w681 (z : Premises) : Frame 681 401 227 214 := by
  have lo : Wall 681 401 227 := carry (b := 680) (D := 400) (by decide) (by decide) (by decide) (w680 z).1
  have hi : Wall 681 402 214 := advance (b := 680) (by decide) (by decide) (weaken (E := 402) (w680 z).2.1 (by decide)) (by decide) (seed (h := 705) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 680) (w680 z).2.2 lo hi (by decide)

theorem w682 (z : Premises) : Frame 682 402 218 213 := by
  have lo : Wall 682 402 218 := advance (b := 681) (by decide) (by decide) (w681 z).2.1 (by decide) (seed (h := 714) (Profile.pathBad 0 [898] (by decide +kernel)) (by decide))
  have hi : Wall 682 403 213 := advance (b := 681) (by decide) (by decide) (weaken (E := 403) (w681 z).2.1 (by decide)) (by decide) (seed (h := 703) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 681) (w681 z).2.2 lo hi (by decide)

theorem w683 (z : Premises) : Frame 683 402 228 212 := by
  have lo : Wall 683 402 228 := advance (b := 682) (by decide) (by decide) (w682 z).1 (by decide) (seed (h := 735) (z.2.2.1.1.2.1.2.2.2) (by decide))
  have hi : Wall 683 403 212 := advance (b := 682) (by decide) (by decide) (w682 z).2.1 (by decide) (seed (h := 702) (Profile.pathBad 0 [893] (by decide +kernel)) (by decide))
  exact extend (b := 682) (w682 z).2.2 lo hi (by decide)

theorem w684 (z : Premises) : Frame 684 403 224 211 := by
  have lo : Wall 684 403 224 := advance (b := 683) (by decide) (by decide) (w683 z).2.1 (by decide) (seed (h := 727) (Profile.pathBad 0 [906] (by decide +kernel)) (by decide))
  have hi : Wall 684 404 211 := advance (b := 683) (by decide) (by decide) (weaken (E := 404) (w683 z).2.1 (by decide)) (by decide) (seed (h := 700) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 683) (w683 z).2.2 lo hi (by decide)

theorem w685 (z : Premises) : Frame 685 403 229 215 := by
  have lo : Wall 685 403 229 := advance (b := 684) (by decide) (by decide) (w684 z).1 (by decide) (seed (h := 738) (z.2.2.1.1.2.2.1.1) (by decide))
  have hi : Wall 685 404 215 := advance (b := 684) (by decide) (by decide) (w684 z).2.1 (by decide) (seed (h := 709) (Profile.pathBad 0 [898] (by decide +kernel)) (by decide))
  exact extend (b := 684) (w684 z).2.2 lo hi (by decide)

theorem w686 (z : Premises) : Frame 686 404 229 214 := by
  have lo : Wall 686 404 229 := carry (b := 685) (D := 403) (by decide) (by decide) (by decide) (w685 z).1
  have hi : Wall 686 405 214 := advance (b := 685) (by decide) (by decide) (weaken (E := 405) (w685 z).2.1 (by decide)) (by decide) (seed (h := 707) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 685) (w685 z).2.2 lo hi (by decide)

theorem w687 (z : Premises) : Frame 687 405 219 213 := by
  have lo : Wall 687 405 219 := advance (b := 686) (by decide) (by decide) (w686 z).2.1 (by decide) (seed (h := 718) (Profile.pathBad 0 [904] (by decide +kernel)) (by decide))
  have hi : Wall 687 406 213 := advance (b := 686) (by decide) (by decide) (weaken (E := 406) (w686 z).2.1 (by decide)) (by decide) (seed (h := 705) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 686) (w686 z).2.2 lo hi (by decide)

theorem w688 (z : Premises) : Frame 688 405 229 213 := by
  have lo : Wall 688 405 229 := advance (b := 687) (by decide) (by decide) (w687 z).1 (by decide) (seed (h := 739) (z.2.2.1.1.2.2.1.2.1) (by decide))
  have hi : Wall 688 406 213 := advance (b := 687) (by decide) (by decide) (w687 z).2.1 (by decide) (seed (h := 706) (Profile.pathBad 0 [899] (by decide +kernel)) (by decide))
  exact extend (b := 687) (w687 z).2.2 lo hi (by decide)

theorem w689 (z : Premises) : Frame 689 406 223 212 := by
  have lo : Wall 689 406 223 := advance (b := 688) (by decide) (by decide) (w688 z).2.1 (by decide) (seed (h := 727) (Profile.pathBad 0 [910] (by decide +kernel)) (by decide))
  have hi : Wall 689 407 212 := advance (b := 688) (by decide) (by decide) (weaken (E := 407) (w688 z).2.1 (by decide)) (by decide) (seed (h := 704) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 688) (w688 z).2.2 lo hi (by decide)

theorem w690 (z : Premises) : Frame 690 406 230 216 := by
  have lo : Wall 690 406 230 := advance (b := 689) (by decide) (by decide) (w689 z).1 (by decide) (seed (h := 742) (z.2.2.1.1.2.2.1.2.2) (by decide))
  have hi : Wall 690 407 216 := advance (b := 689) (by decide) (by decide) (w689 z).2.1 (by decide) (seed (h := 713) (Profile.pathBad 0 [904] (by decide +kernel)) (by decide))
  exact extend (b := 689) (w689 z).2.2 lo hi (by decide)

theorem w691 (z : Premises) : Frame 691 407 230 215 := by
  have lo : Wall 691 407 230 := carry (b := 690) (D := 406) (by decide) (by decide) (by decide) (w690 z).1
  have hi : Wall 691 408 215 := advance (b := 690) (by decide) (by decide) (weaken (E := 408) (w690 z).2.1 (by decide)) (by decide) (seed (h := 711) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 690) (w690 z).2.2 lo hi (by decide)

theorem w692 (z : Premises) : Frame 692 408 219 214 := by
  have lo : Wall 692 408 219 := advance (b := 691) (by decide) (by decide) (w691 z).2.1 (by decide) (seed (h := 720) (Profile.pathBad 0 [909] (by decide +kernel)) (by decide))
  have hi : Wall 692 409 214 := advance (b := 691) (by decide) (by decide) (weaken (E := 409) (w691 z).2.1 (by decide)) (by decide) (seed (h := 709) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 691) (w691 z).2.2 lo hi (by decide)

theorem w693 (z : Premises) : Frame 693 408 230 214 := by
  have lo : Wall 693 408 230 := advance (b := 692) (by decide) (by decide) (w692 z).1 (by decide) (seed (h := 743) (z.2.2.1.1.2.2.2.1) (by decide))
  have hi : Wall 693 409 214 := advance (b := 692) (by decide) (by decide) (w692 z).2.1 (by decide) (seed (h := 710) (Profile.pathBad 0 [905] (by decide +kernel)) (by decide))
  exact extend (b := 692) (w692 z).2.2 lo hi (by decide)

theorem w694 (z : Premises) : Frame 694 409 223 213 := by
  have lo : Wall 694 409 223 := advance (b := 693) (by decide) (by decide) (w693 z).2.1 (by decide) (seed (h := 729) (Profile.pathBad 0 [915] (by decide +kernel)) (by decide))
  have hi : Wall 694 410 213 := advance (b := 693) (by decide) (by decide) (weaken (E := 410) (w693 z).2.1 (by decide)) (by decide) (seed (h := 708) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 693) (w693 z).2.2 lo hi (by decide)

theorem w695 (z : Premises) : Frame 695 409 232 216 := by
  have lo : Wall 695 409 232 := advance (b := 694) (by decide) (by decide) (w694 z).1 (by decide) (seed (h := 748) (z.2.2.1.1.2.2.2.2.1) (by decide))
  have hi : Wall 695 410 216 := advance (b := 694) (by decide) (by decide) (w694 z).2.1 (by decide) (seed (h := 715) (Profile.pathBad 0 [909] (by decide +kernel)) (by decide))
  exact extend (b := 694) (w694 z).2.2 lo hi (by decide)

theorem w696 (z : Premises) : Frame 696 410 229 215 := by
  have lo : Wall 696 410 229 := advance (b := 695) (by decide) (by decide) (w695 z).2.1 (by decide) (seed (h := 742) (Profile.pathBad 0 [923, 921] (by decide +kernel)) (by decide))
  have hi : Wall 696 411 215 := advance (b := 695) (by decide) (by decide) (weaken (E := 411) (w695 z).2.1 (by decide)) (by decide) (seed (h := 713) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 695) (w695 z).2.2 lo hi (by decide)

theorem w697 (z : Premises) : Frame 697 410 233 219 := by
  have lo : Wall 697 410 233 := advance (b := 696) (by decide) (by decide) (w696 z).1 (by decide) (seed (h := 751) (z.2.2.1.1.2.2.2.2.2) (by decide))
  have hi : Wall 697 411 219 := advance (b := 696) (by decide) (by decide) (w696 z).2.1 (by decide) (seed (h := 722) (Profile.pathBad 0 [914] (by decide +kernel)) (by decide))
  exact extend (b := 696) (w696 z).2.2 lo hi (by decide)

theorem w698 (z : Premises) : Frame 698 411 233 218 := by
  have lo : Wall 698 411 233 := carry (b := 697) (D := 410) (by decide) (by decide) (by decide) (w697 z).1
  have hi : Wall 698 412 218 := advance (b := 697) (by decide) (by decide) (weaken (E := 412) (w697 z).2.1 (by decide)) (by decide) (seed (h := 720) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 697) (w697 z).2.2 lo hi (by decide)

theorem w699 (z : Premises) : Frame 699 412 223 217 := by
  have lo : Wall 699 412 223 := advance (b := 698) (by decide) (by decide) (w698 z).2.1 (by decide) (seed (h := 731) (Profile.pathBad 0 [920] (by decide +kernel)) (by decide))
  have hi : Wall 699 413 217 := advance (b := 698) (by decide) (by decide) (weaken (E := 413) (w698 z).2.1 (by decide)) (by decide) (seed (h := 718) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 698) (w698 z).2.2 lo hi (by decide)

theorem w700 (z : Premises) : Frame 700 412 233 217 := by
  have lo : Wall 700 412 233 := advance (b := 699) (by decide) (by decide) (w699 z).1 (by decide) (seed (h := 752) (z.2.2.1.2.1.1.1.1) (by decide))
  have hi : Wall 700 413 217 := advance (b := 699) (by decide) (by decide) (w699 z).2.1 (by decide) (seed (h := 719) (Profile.pathBad 0 [915] (by decide +kernel)) (by decide))
  exact extend (b := 699) (w699 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
