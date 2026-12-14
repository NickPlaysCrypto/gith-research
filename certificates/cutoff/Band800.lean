import Band700
namespace GroupCutoff.Strategy.Sweep
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem w701 (z : Premises) : Frame 701 413 228 216 := by
  have lo : Wall 701 413 228 := advance (b := 700) (by decide) (by decide) (w700 z).2.1 (by decide) (seed (h := 742) (Profile.pathBad 0 [927] (by decide +kernel)) (by decide))
  have hi : Wall 701 414 216 := advance (b := 700) (by decide) (by decide) (weaken (E := 414) (w700 z).2.1 (by decide)) (by decide) (seed (h := 717) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 700) (w700 z).2.2 lo hi (by decide)

theorem w702 (z : Premises) : Frame 702 413 235 220 := by
  have lo : Wall 702 413 235 := advance (b := 701) (by decide) (by decide) (w701 z).1 (by decide) (seed (h := 757) (z.2.2.1.2.1.1.1.2) (by decide))
  have hi : Wall 702 414 220 := advance (b := 701) (by decide) (by decide) (w701 z).2.1 (by decide) (seed (h := 726) (Profile.pathBad 0 [920] (by decide +kernel)) (by decide))
  exact extend (b := 701) (w701 z).2.2 lo hi (by decide)

theorem w703 (z : Premises) : Frame 703 414 235 219 := by
  have lo : Wall 703 414 235 := carry (b := 702) (D := 413) (by decide) (by decide) (by decide) (w702 z).1
  have hi : Wall 703 415 219 := advance (b := 702) (by decide) (by decide) (weaken (E := 415) (w702 z).2.1 (by decide)) (by decide) (seed (h := 724) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 702) (w702 z).2.2 lo hi (by decide)

theorem w704 (z : Premises) : Frame 704 415 223 218 := by
  have lo : Wall 704 415 223 := advance (b := 703) (by decide) (by decide) (w703 z).2.1 (by decide) (seed (h := 733) (Profile.pathBad 0 [925] (by decide +kernel)) (by decide))
  have hi : Wall 704 416 218 := advance (b := 703) (by decide) (by decide) (weaken (E := 416) (w703 z).2.1 (by decide)) (by decide) (seed (h := 722) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 703) (w703 z).2.2 lo hi (by decide)

theorem w705 (z : Premises) : Frame 705 415 235 218 := by
  have lo : Wall 705 415 235 := advance (b := 704) (by decide) (by decide) (w704 z).1 (by decide) (seed (h := 758) (z.2.2.1.2.1.1.2.1) (by decide))
  have hi : Wall 705 416 218 := advance (b := 704) (by decide) (by decide) (w704 z).2.1 (by decide) (seed (h := 723) (Profile.pathBad 0 [921] (by decide +kernel)) (by decide))
  exact extend (b := 704) (w704 z).2.2 lo hi (by decide)

theorem w706 (z : Premises) : Frame 706 416 228 217 := by
  have lo : Wall 706 416 228 := advance (b := 705) (by decide) (by decide) (w705 z).2.1 (by decide) (seed (h := 744) (Profile.pathBad 0 [932] (by decide +kernel)) (by decide))
  have hi : Wall 706 417 217 := advance (b := 705) (by decide) (by decide) (weaken (E := 417) (w705 z).2.1 (by decide)) (by decide) (seed (h := 721) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 705) (w705 z).2.2 lo hi (by decide)

theorem w707 (z : Premises) : Frame 707 416 236 221 := by
  have lo : Wall 707 416 236 := advance (b := 706) (by decide) (by decide) (w706 z).1 (by decide) (seed (h := 761) (z.2.2.1.2.1.1.2.2.1) (by decide))
  have hi : Wall 707 417 221 := advance (b := 706) (by decide) (by decide) (w706 z).2.1 (by decide) (seed (h := 730) (Profile.pathBad 0 [926] (by decide +kernel)) (by decide))
  exact extend (b := 706) (w706 z).2.2 lo hi (by decide)

theorem w708 (z : Premises) : Frame 708 417 236 220 := by
  have lo : Wall 708 417 236 := carry (b := 707) (D := 416) (by decide) (by decide) (by decide) (w707 z).1
  have hi : Wall 708 418 220 := advance (b := 707) (by decide) (by decide) (weaken (E := 418) (w707 z).2.1 (by decide)) (by decide) (seed (h := 728) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 707) (w707 z).2.2 lo hi (by decide)

theorem w709 (z : Premises) : Frame 709 418 224 219 := by
  have lo : Wall 709 418 224 := advance (b := 708) (by decide) (by decide) (w708 z).2.1 (by decide) (seed (h := 737) (Profile.pathBad 0 [931] (by decide +kernel)) (by decide))
  have hi : Wall 709 419 219 := advance (b := 708) (by decide) (by decide) (weaken (E := 419) (w708 z).2.1 (by decide)) (by decide) (seed (h := 726) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 708) (w708 z).2.2 lo hi (by decide)

theorem w710 (z : Premises) : Frame 710 418 234 219 := by
  have lo : Wall 710 418 234 := advance (b := 709) (by decide) (by decide) (w709 z).1 (by decide) (seed (h := 758) (z.2.2.1.2.1.1.2.2.2) (by decide))
  have hi : Wall 710 419 219 := advance (b := 709) (by decide) (by decide) (w709 z).2.1 (by decide) (seed (h := 727) (Profile.pathBad 0 [927] (by decide +kernel)) (by decide))
  exact extend (b := 709) (w709 z).2.2 lo hi (by decide)

theorem w711 (z : Premises) : Frame 711 419 228 218 := by
  have lo : Wall 711 419 228 := advance (b := 710) (by decide) (by decide) (w710 z).2.1 (by decide) (seed (h := 746) (Profile.pathBad 0 [937] (by decide +kernel)) (by decide))
  have hi : Wall 711 420 218 := advance (b := 710) (by decide) (by decide) (weaken (E := 420) (w710 z).2.1 (by decide)) (by decide) (seed (h := 725) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 710) (w710 z).2.2 lo hi (by decide)

theorem w712 (z : Premises) : Frame 712 419 238 221 := by
  have lo : Wall 712 419 238 := advance (b := 711) (by decide) (by decide) (w711 z).1 (by decide) (seed (h := 767) (z.2.2.1.2.1.2.1.1) (by decide))
  have hi : Wall 712 420 221 := advance (b := 711) (by decide) (by decide) (w711 z).2.1 (by decide) (seed (h := 732) (Profile.pathBad 0 [931] (by decide +kernel)) (by decide))
  exact extend (b := 711) (w711 z).2.2 lo hi (by decide)

theorem w713 (z : Premises) : Frame 713 420 233 220 := by
  have lo : Wall 713 420 233 := advance (b := 712) (by decide) (by decide) (w712 z).2.1 (by decide) (seed (h := 757) (Profile.pathBad 0 [944] (by decide +kernel)) (by decide))
  have hi : Wall 713 421 220 := advance (b := 712) (by decide) (by decide) (weaken (E := 421) (w712 z).2.1 (by decide)) (by decide) (seed (h := 730) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 712) (w712 z).2.2 lo hi (by decide)

theorem w714 (z : Premises) : Frame 714 420 239 224 := by
  have lo : Wall 714 420 239 := advance (b := 713) (by decide) (by decide) (w713 z).1 (by decide) (seed (h := 770) (z.2.2.1.2.1.2.1.2.1) (by decide))
  have hi : Wall 714 421 224 := advance (b := 713) (by decide) (by decide) (w713 z).2.1 (by decide) (seed (h := 739) (Profile.pathBad 0 [936] (by decide +kernel)) (by decide))
  exact extend (b := 713) (w713 z).2.2 lo hi (by decide)

theorem w715 (z : Premises) : Frame 715 421 239 223 := by
  have lo : Wall 715 421 239 := carry (b := 714) (D := 420) (by decide) (by decide) (by decide) (w714 z).1
  have hi : Wall 715 422 223 := advance (b := 714) (by decide) (by decide) (weaken (E := 422) (w714 z).2.1 (by decide)) (by decide) (seed (h := 737) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 714) (w714 z).2.2 lo hi (by decide)

theorem w716 (z : Premises) : Frame 716 422 228 222 := by
  have lo : Wall 716 422 228 := advance (b := 715) (by decide) (by decide) (w715 z).2.1 (by decide) (seed (h := 748) (Profile.pathBad 0 [942] (by decide +kernel)) (by decide))
  have hi : Wall 716 423 222 := advance (b := 715) (by decide) (by decide) (weaken (E := 423) (w715 z).2.1 (by decide)) (by decide) (seed (h := 735) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 715) (w715 z).2.2 lo hi (by decide)

theorem w717 (z : Premises) : Frame 717 422 239 222 := by
  have lo : Wall 717 422 239 := advance (b := 716) (by decide) (by decide) (w716 z).1 (by decide) (seed (h := 771) (z.2.2.1.2.1.2.1.2.2) (by decide))
  have hi : Wall 717 423 222 := advance (b := 716) (by decide) (by decide) (w716 z).2.1 (by decide) (seed (h := 736) (Profile.pathBad 0 [937] (by decide +kernel)) (by decide))
  exact extend (b := 716) (w716 z).2.2 lo hi (by decide)

theorem w718 (z : Premises) : Frame 718 423 232 221 := by
  have lo : Wall 718 423 232 := advance (b := 717) (by decide) (by decide) (w717 z).2.1 (by decide) (seed (h := 757) (Profile.pathBad 0 [948] (by decide +kernel)) (by decide))
  have hi : Wall 718 424 221 := advance (b := 717) (by decide) (by decide) (weaken (E := 424) (w717 z).2.1 (by decide)) (by decide) (seed (h := 734) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 717) (w717 z).2.2 lo hi (by decide)

theorem w719 (z : Premises) : Frame 719 423 240 225 := by
  have lo : Wall 719 423 240 := advance (b := 718) (by decide) (by decide) (w718 z).1 (by decide) (seed (h := 774) (z.2.2.1.2.1.2.2.1) (by decide))
  have hi : Wall 719 424 225 := advance (b := 718) (by decide) (by decide) (w718 z).2.1 (by decide) (seed (h := 743) (Profile.pathBad 0 [942] (by decide +kernel)) (by decide))
  exact extend (b := 718) (w718 z).2.2 lo hi (by decide)

theorem w720 (z : Premises) : Frame 720 424 240 224 := by
  have lo : Wall 720 424 240 := carry (b := 719) (D := 423) (by decide) (by decide) (by decide) (w719 z).1
  have hi : Wall 720 425 224 := advance (b := 719) (by decide) (by decide) (weaken (E := 425) (w719 z).2.1 (by decide)) (by decide) (seed (h := 741) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 719) (w719 z).2.2 lo hi (by decide)

theorem w721 (z : Premises) : Frame 721 425 228 223 := by
  have lo : Wall 721 425 228 := advance (b := 720) (by decide) (by decide) (w720 z).2.1 (by decide) (seed (h := 750) (Profile.pathBad 0 [947] (by decide +kernel)) (by decide))
  have hi : Wall 721 426 223 := advance (b := 720) (by decide) (by decide) (weaken (E := 426) (w720 z).2.1 (by decide)) (by decide) (seed (h := 739) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 720) (w720 z).2.2 lo hi (by decide)

theorem w722 (z : Premises) : Frame 722 425 240 223 := by
  have lo : Wall 722 425 240 := advance (b := 721) (by decide) (by decide) (w721 z).1 (by decide) (seed (h := 775) (z.2.2.1.2.1.2.2.2.1) (by decide))
  have hi : Wall 722 426 223 := advance (b := 721) (by decide) (by decide) (w721 z).2.1 (by decide) (seed (h := 740) (Profile.pathBad 0 [943] (by decide +kernel)) (by decide))
  exact extend (b := 721) (w721 z).2.2 lo hi (by decide)

theorem w723 (z : Premises) : Frame 723 426 232 222 := by
  have lo : Wall 723 426 232 := advance (b := 722) (by decide) (by decide) (w722 z).2.1 (by decide) (seed (h := 759) (Profile.pathBad 0 [953] (by decide +kernel)) (by decide))
  have hi : Wall 723 427 222 := advance (b := 722) (by decide) (by decide) (weaken (E := 427) (w722 z).2.1 (by decide)) (by decide) (seed (h := 738) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 722) (w722 z).2.2 lo hi (by decide)

theorem w724 (z : Premises) : Frame 724 426 242 226 := by
  have lo : Wall 724 426 242 := advance (b := 723) (by decide) (by decide) (w723 z).1 (by decide) (seed (h := 780) (z.2.2.1.2.1.2.2.2.2) (by decide))
  have hi : Wall 724 427 226 := advance (b := 723) (by decide) (by decide) (w723 z).2.1 (by decide) (seed (h := 747) (Profile.pathBad 0 [948] (by decide +kernel)) (by decide))
  exact extend (b := 723) (w723 z).2.2 lo hi (by decide)

theorem w725 (z : Premises) : Frame 725 427 238 225 := by
  have lo : Wall 725 427 238 := advance (b := 724) (by decide) (by decide) (w724 z).2.1 (by decide) (seed (h := 772) (Profile.pathBad 0 [961, 959] (by decide +kernel)) (by decide))
  have hi : Wall 725 428 225 := advance (b := 724) (by decide) (by decide) (weaken (E := 428) (w724 z).2.1 (by decide)) (by decide) (seed (h := 745) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 724) (w724 z).2.2 lo hi (by decide)

theorem w726 (z : Premises) : Frame 726 428 229 224 := by
  have lo : Wall 726 428 229 := advance (b := 725) (by decide) (by decide) (w725 z).2.1 (by decide) (seed (h := 754) (Profile.pathBad 0 [953] (by decide +kernel)) (by decide))
  have hi : Wall 726 429 224 := advance (b := 725) (by decide) (by decide) (weaken (E := 429) (w725 z).2.1 (by decide)) (by decide) (seed (h := 743) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 725) (w725 z).2.2 lo hi (by decide)

theorem w727 (z : Premises) : Frame 727 428 238 224 := by
  have lo : Wall 727 428 238 := advance (b := 726) (by decide) (by decide) (w726 z).1 (by decide) (seed (h := 773) (z.2.2.1.2.2.1.1.1) (by decide))
  have hi : Wall 727 429 224 := advance (b := 726) (by decide) (by decide) (w726 z).2.1 (by decide) (seed (h := 744) (Profile.pathBad 0 [949] (by decide +kernel)) (by decide))
  exact extend (b := 726) (w726 z).2.2 lo hi (by decide)

theorem w728 (z : Premises) : Frame 728 429 232 223 := by
  have lo : Wall 728 429 232 := advance (b := 727) (by decide) (by decide) (w727 z).2.1 (by decide) (seed (h := 761) (Profile.pathBad 0 [958] (by decide +kernel)) (by decide))
  have hi : Wall 728 430 223 := advance (b := 727) (by decide) (by decide) (weaken (E := 430) (w727 z).2.1 (by decide)) (by decide) (seed (h := 742) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 727) (w727 z).2.2 lo hi (by decide)

theorem w729 (z : Premises) : Frame 729 429 243 226 := by
  have lo : Wall 729 429 243 := advance (b := 728) (by decide) (by decide) (w728 z).1 (by decide) (seed (h := 784) (z.2.2.1.2.2.1.1.2) (by decide))
  have hi : Wall 729 430 226 := advance (b := 728) (by decide) (by decide) (w728 z).2.1 (by decide) (seed (h := 749) (Profile.pathBad 0 [953] (by decide +kernel)) (by decide))
  exact extend (b := 728) (w728 z).2.2 lo hi (by decide)

theorem w730 (z : Premises) : Frame 730 430 237 225 := by
  have lo : Wall 730 430 237 := advance (b := 729) (by decide) (by decide) (w729 z).2.1 (by decide) (seed (h := 772) (Profile.pathBad 0 [965] (by decide +kernel)) (by decide))
  have hi : Wall 730 431 225 := advance (b := 729) (by decide) (by decide) (weaken (E := 431) (w729 z).2.1 (by decide)) (by decide) (seed (h := 747) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 729) (w729 z).2.2 lo hi (by decide)

theorem w731 (z : Premises) : Frame 731 430 244 229 := by
  have lo : Wall 731 430 244 := advance (b := 730) (by decide) (by decide) (w730 z).1 (by decide) (seed (h := 787) (z.2.2.1.2.2.1.2.1) (by decide))
  have hi : Wall 731 431 229 := advance (b := 730) (by decide) (by decide) (w730 z).2.1 (by decide) (seed (h := 756) (Profile.pathBad 0 [958] (by decide +kernel)) (by decide))
  exact extend (b := 730) (w730 z).2.2 lo hi (by decide)

theorem w732 (z : Premises) : Frame 732 431 244 228 := by
  have lo : Wall 732 431 244 := carry (b := 731) (D := 430) (by decide) (by decide) (by decide) (w731 z).1
  have hi : Wall 732 432 228 := advance (b := 731) (by decide) (by decide) (weaken (E := 432) (w731 z).2.1 (by decide)) (by decide) (seed (h := 754) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 731) (w731 z).2.2 lo hi (by decide)

theorem w733 (z : Premises) : Frame 733 432 233 227 := by
  have lo : Wall 733 432 233 := advance (b := 732) (by decide) (by decide) (w732 z).2.1 (by decide) (seed (h := 765) (Profile.pathBad 0 [964] (by decide +kernel)) (by decide))
  have hi : Wall 733 433 227 := advance (b := 732) (by decide) (by decide) (weaken (E := 433) (w732 z).2.1 (by decide)) (by decide) (seed (h := 752) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 732) (w732 z).2.2 lo hi (by decide)

theorem w734 (z : Premises) : Frame 734 432 244 227 := by
  have lo : Wall 734 432 244 := advance (b := 733) (by decide) (by decide) (w733 z).1 (by decide) (seed (h := 788) (z.2.2.1.2.2.1.2.2.1) (by decide))
  have hi : Wall 734 433 227 := advance (b := 733) (by decide) (by decide) (w733 z).2.1 (by decide) (seed (h := 753) (Profile.pathBad 0 [959] (by decide +kernel)) (by decide))
  exact extend (b := 733) (w733 z).2.2 lo hi (by decide)

theorem w735 (z : Premises) : Frame 735 433 237 226 := by
  have lo : Wall 735 433 237 := advance (b := 734) (by decide) (by decide) (w734 z).2.1 (by decide) (seed (h := 774) (Profile.pathBad 0 [970] (by decide +kernel)) (by decide))
  have hi : Wall 735 434 226 := advance (b := 734) (by decide) (by decide) (weaken (E := 434) (w734 z).2.1 (by decide)) (by decide) (seed (h := 751) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 734) (w734 z).2.2 lo hi (by decide)

theorem w736 (z : Premises) : Frame 736 433 246 230 := by
  have lo : Wall 736 433 246 := advance (b := 735) (by decide) (by decide) (w735 z).1 (by decide) (seed (h := 793) (z.2.2.1.2.2.1.2.2.2) (by decide))
  have hi : Wall 736 434 230 := advance (b := 735) (by decide) (by decide) (w735 z).2.1 (by decide) (seed (h := 760) (Profile.pathBad 0 [964] (by decide +kernel)) (by decide))
  exact extend (b := 735) (w735 z).2.2 lo hi (by decide)

theorem w737 (z : Premises) : Frame 737 434 245 229 := by
  have lo : Wall 737 434 245 := advance (b := 736) (by decide) (by decide) (w736 z).2.1 (by decide) (seed (h := 791) (Profile.pathBad 0 [980, 978] (by decide +kernel)) (by decide))
  have hi : Wall 737 435 229 := advance (b := 736) (by decide) (by decide) (weaken (E := 435) (w736 z).2.1 (by decide)) (by decide) (seed (h := 758) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 736) (w736 z).2.2 lo hi (by decide)

theorem w738 (z : Premises) : Frame 738 435 233 228 := by
  have lo : Wall 738 435 233 := advance (b := 737) (by decide) (by decide) (w737 z).2.1 (by decide) (seed (h := 767) (Profile.pathBad 0 [969] (by decide +kernel)) (by decide))
  have hi : Wall 738 436 228 := advance (b := 737) (by decide) (by decide) (weaken (E := 436) (w737 z).2.1 (by decide)) (by decide) (seed (h := 756) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 737) (w737 z).2.2 lo hi (by decide)

theorem w739 (z : Premises) : Frame 739 435 243 228 := by
  have lo : Wall 739 435 243 := advance (b := 738) (by decide) (by decide) (w738 z).1 (by decide) (seed (h := 788) (z.2.2.1.2.2.2.1.1) (by decide))
  have hi : Wall 739 436 228 := advance (b := 738) (by decide) (by decide) (w738 z).2.1 (by decide) (seed (h := 757) (Profile.pathBad 0 [965] (by decide +kernel)) (by decide))
  exact extend (b := 738) (w738 z).2.2 lo hi (by decide)

theorem w740 (z : Premises) : Frame 740 436 237 227 := by
  have lo : Wall 740 436 237 := advance (b := 739) (by decide) (by decide) (w739 z).2.1 (by decide) (seed (h := 776) (Profile.pathBad 0 [975] (by decide +kernel)) (by decide))
  have hi : Wall 740 437 227 := advance (b := 739) (by decide) (by decide) (weaken (E := 437) (w739 z).2.1 (by decide)) (by decide) (seed (h := 755) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 739) (w739 z).2.2 lo hi (by decide)

theorem w741 (z : Premises) : Frame 741 436 247 231 := by
  have lo : Wall 741 436 247 := advance (b := 740) (by decide) (by decide) (w740 z).1 (by decide) (seed (h := 797) (z.2.2.1.2.2.2.1.2.1) (by decide))
  have hi : Wall 741 437 231 := advance (b := 740) (by decide) (by decide) (w740 z).2.1 (by decide) (seed (h := 764) (Profile.pathBad 0 [970] (by decide +kernel)) (by decide))
  exact extend (b := 740) (w740 z).2.2 lo hi (by decide)

theorem w742 (z : Premises) : Frame 742 437 242 230 := by
  have lo : Wall 742 437 242 := advance (b := 741) (by decide) (by decide) (w741 z).2.1 (by decide) (seed (h := 787) (Profile.pathBad 0 [982, 980] (by decide +kernel)) (by decide))
  have hi : Wall 742 438 230 := advance (b := 741) (by decide) (by decide) (weaken (E := 438) (w741 z).2.1 (by decide)) (by decide) (seed (h := 762) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 741) (w741 z).2.2 lo hi (by decide)

theorem w743 (z : Premises) : Frame 743 438 234 229 := by
  have lo : Wall 743 438 234 := advance (b := 742) (by decide) (by decide) (w742 z).2.1 (by decide) (seed (h := 771) (Profile.pathBad 0 [975] (by decide +kernel)) (by decide))
  have hi : Wall 743 439 229 := advance (b := 742) (by decide) (by decide) (weaken (E := 439) (w742 z).2.1 (by decide)) (by decide) (seed (h := 760) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 742) (w742 z).2.2 lo hi (by decide)

theorem w744 (z : Premises) : Frame 744 438 243 229 := by
  have lo : Wall 744 438 243 := advance (b := 743) (by decide) (by decide) (w743 z).1 (by decide) (seed (h := 790) (z.2.2.1.2.2.2.1.2.2) (by decide))
  have hi : Wall 744 439 229 := advance (b := 743) (by decide) (by decide) (w743 z).2.1 (by decide) (seed (h := 761) (Profile.pathBad 0 [971] (by decide +kernel)) (by decide))
  exact extend (b := 743) (w743 z).2.2 lo hi (by decide)

theorem w745 (z : Premises) : Frame 745 439 237 228 := by
  have lo : Wall 745 439 237 := advance (b := 744) (by decide) (by decide) (w744 z).2.1 (by decide) (seed (h := 778) (Profile.pathBad 0 [980] (by decide +kernel)) (by decide))
  have hi : Wall 745 440 228 := advance (b := 744) (by decide) (by decide) (weaken (E := 440) (w744 z).2.1 (by decide)) (by decide) (seed (h := 759) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 744) (w744 z).2.2 lo hi (by decide)

theorem w746 (z : Premises) : Frame 746 439 249 231 := by
  have lo : Wall 746 439 249 := advance (b := 745) (by decide) (by decide) (w745 z).1 (by decide) (seed (h := 803) (z.2.2.1.2.2.2.2.1) (by decide))
  have hi : Wall 746 440 231 := advance (b := 745) (by decide) (by decide) (w745 z).2.1 (by decide) (seed (h := 766) (Profile.pathBad 0 [975] (by decide +kernel)) (by decide))
  exact extend (b := 745) (w745 z).2.2 lo hi (by decide)

theorem w747 (z : Premises) : Frame 747 440 242 230 := by
  have lo : Wall 747 440 242 := advance (b := 746) (by decide) (by decide) (w746 z).2.1 (by decide) (seed (h := 789) (Profile.pathBad 0 [987] (by decide +kernel)) (by decide))
  have hi : Wall 747 441 230 := advance (b := 746) (by decide) (by decide) (weaken (E := 441) (w746 z).2.1 (by decide)) (by decide) (seed (h := 764) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 746) (w746 z).2.2 lo hi (by decide)

theorem w748 (z : Premises) : Frame 748 440 249 234 := by
  have lo : Wall 748 440 249 := advance (b := 747) (by decide) (by decide) (w747 z).1 (by decide) (seed (h := 804) (z.2.2.1.2.2.2.2.2.1) (by decide))
  have hi : Wall 748 441 234 := advance (b := 747) (by decide) (by decide) (w747 z).2.1 (by decide) (seed (h := 773) (Profile.pathBad 0 [980] (by decide +kernel)) (by decide))
  exact extend (b := 747) (w747 z).2.2 lo hi (by decide)

theorem w749 (z : Premises) : Frame 749 441 249 233 := by
  have lo : Wall 749 441 249 := carry (b := 748) (D := 440) (by decide) (by decide) (by decide) (w748 z).1
  have hi : Wall 749 442 233 := advance (b := 748) (by decide) (by decide) (weaken (E := 442) (w748 z).2.1 (by decide)) (by decide) (seed (h := 771) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 748) (w748 z).2.2 lo hi (by decide)

theorem w750 (z : Premises) : Frame 750 442 238 232 := by
  have lo : Wall 750 442 238 := advance (b := 749) (by decide) (by decide) (w749 z).2.1 (by decide) (seed (h := 782) (Profile.pathBad 0 [986] (by decide +kernel)) (by decide))
  have hi : Wall 750 443 232 := advance (b := 749) (by decide) (by decide) (weaken (E := 443) (w749 z).2.1 (by decide)) (by decide) (seed (h := 769) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 749) (w749 z).2.2 lo hi (by decide)

theorem w751 (z : Premises) : Frame 751 442 249 232 := by
  have lo : Wall 751 442 249 := advance (b := 750) (by decide) (by decide) (w750 z).1 (by decide) (seed (h := 805) (z.2.2.1.2.2.2.2.2.2) (by decide))
  have hi : Wall 751 443 232 := advance (b := 750) (by decide) (by decide) (w750 z).2.1 (by decide) (seed (h := 770) (Profile.pathBad 0 [981] (by decide +kernel)) (by decide))
  exact extend (b := 750) (w750 z).2.2 lo hi (by decide)

theorem w752 (z : Premises) : Frame 752 443 241 231 := by
  have lo : Wall 752 443 241 := advance (b := 751) (by decide) (by decide) (w751 z).2.1 (by decide) (seed (h := 789) (Profile.pathBad 0 [991] (by decide +kernel)) (by decide))
  have hi : Wall 752 444 231 := advance (b := 751) (by decide) (by decide) (weaken (E := 444) (w751 z).2.1 (by decide)) (by decide) (seed (h := 768) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 751) (w751 z).2.2 lo hi (by decide)

theorem w753 (z : Premises) : Frame 753 443 251 235 := by
  have lo : Wall 753 443 251 := advance (b := 752) (by decide) (by decide) (w752 z).1 (by decide) (seed (h := 810) (z.2.2.2.1.1.1.1.1) (by decide))
  have hi : Wall 753 444 235 := advance (b := 752) (by decide) (by decide) (w752 z).2.1 (by decide) (seed (h := 777) (Profile.pathBad 0 [986] (by decide +kernel)) (by decide))
  exact extend (b := 752) (w752 z).2.2 lo hi (by decide)

theorem w754 (z : Premises) : Frame 754 444 248 234 := by
  have lo : Wall 754 444 248 := advance (b := 753) (by decide) (by decide) (w753 z).2.1 (by decide) (seed (h := 804) (Profile.pathBad 0 [1000, 998] (by decide +kernel)) (by decide))
  have hi : Wall 754 445 234 := advance (b := 753) (by decide) (by decide) (weaken (E := 445) (w753 z).2.1 (by decide)) (by decide) (seed (h := 775) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 753) (w753 z).2.2 lo hi (by decide)

theorem w755 (z : Premises) : Frame 755 445 238 233 := by
  have lo : Wall 755 445 238 := advance (b := 754) (by decide) (by decide) (w754 z).2.1 (by decide) (seed (h := 784) (Profile.pathBad 0 [991] (by decide +kernel)) (by decide))
  have hi : Wall 755 446 233 := advance (b := 754) (by decide) (by decide) (weaken (E := 446) (w754 z).2.1 (by decide)) (by decide) (seed (h := 773) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 754) (w754 z).2.2 lo hi (by decide)

theorem w756 (z : Premises) : Frame 756 445 247 233 := by
  have lo : Wall 756 445 247 := advance (b := 755) (by decide) (by decide) (w755 z).1 (by decide) (seed (h := 803) (z.2.2.2.1.1.1.1.2) (by decide))
  have hi : Wall 756 446 233 := advance (b := 755) (by decide) (by decide) (w755 z).2.1 (by decide) (seed (h := 774) (Profile.pathBad 0 [987] (by decide +kernel)) (by decide))
  exact extend (b := 755) (w755 z).2.2 lo hi (by decide)

theorem w757 (z : Premises) : Frame 757 446 242 232 := by
  have lo : Wall 757 446 242 := advance (b := 756) (by decide) (by decide) (w756 z).2.1 (by decide) (seed (h := 793) (Profile.pathBad 0 [997] (by decide +kernel)) (by decide))
  have hi : Wall 757 447 232 := advance (b := 756) (by decide) (by decide) (weaken (E := 447) (w756 z).2.1 (by decide)) (by decide) (seed (h := 772) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 756) (w756 z).2.2 lo hi (by decide)

theorem w758 (z : Premises) : Frame 758 446 253 236 := by
  have lo : Wall 758 446 253 := advance (b := 757) (by decide) (by decide) (w757 z).1 (by decide) (seed (h := 816) (z.2.2.2.1.1.1.2.1) (by decide))
  have hi : Wall 758 447 236 := advance (b := 757) (by decide) (by decide) (w757 z).2.1 (by decide) (seed (h := 781) (Profile.pathBad 0 [992] (by decide +kernel)) (by decide))
  exact extend (b := 757) (w757 z).2.2 lo hi (by decide)

theorem w759 (z : Premises) : Frame 759 447 246 235 := by
  have lo : Wall 759 447 246 := advance (b := 758) (by decide) (by decide) (w758 z).2.1 (by decide) (seed (h := 802) (Profile.pathBad 0 [1003] (by decide +kernel)) (by decide))
  have hi : Wall 759 448 235 := advance (b := 758) (by decide) (by decide) (weaken (E := 448) (w758 z).2.1 (by decide)) (by decide) (seed (h := 779) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 758) (w758 z).2.2 lo hi (by decide)

theorem w760 (z : Premises) : Frame 760 448 239 234 := by
  have lo : Wall 760 448 239 := advance (b := 759) (by decide) (by decide) (w759 z).2.1 (by decide) (seed (h := 788) (Profile.pathBad 0 [997] (by decide +kernel)) (by decide))
  have hi : Wall 760 449 234 := advance (b := 759) (by decide) (by decide) (weaken (E := 449) (w759 z).2.1 (by decide)) (by decide) (seed (h := 777) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 759) (w759 z).2.2 lo hi (by decide)

theorem w761 (z : Premises) : Frame 761 448 248 234 := by
  have lo : Wall 761 448 248 := advance (b := 760) (by decide) (by decide) (w760 z).1 (by decide) (seed (h := 807) (z.2.2.2.1.1.1.2.2.1) (by decide))
  have hi : Wall 761 449 234 := advance (b := 760) (by decide) (by decide) (w760 z).2.1 (by decide) (seed (h := 778) (Profile.pathBad 0 [993] (by decide +kernel)) (by decide))
  exact extend (b := 760) (w760 z).2.2 lo hi (by decide)

theorem w762 (z : Premises) : Frame 762 449 242 233 := by
  have lo : Wall 762 449 242 := advance (b := 761) (by decide) (by decide) (w761 z).2.1 (by decide) (seed (h := 795) (Profile.pathBad 0 [1002] (by decide +kernel)) (by decide))
  have hi : Wall 762 450 233 := advance (b := 761) (by decide) (by decide) (weaken (E := 450) (w761 z).2.1 (by decide)) (by decide) (seed (h := 776) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 761) (w761 z).2.2 lo hi (by decide)

theorem w763 (z : Premises) : Frame 763 449 255 236 := by
  have lo : Wall 763 449 255 := advance (b := 762) (by decide) (by decide) (w762 z).1 (by decide) (seed (h := 822) (z.2.2.2.1.1.1.2.2.2) (by decide))
  have hi : Wall 763 450 236 := advance (b := 762) (by decide) (by decide) (w762 z).2.1 (by decide) (seed (h := 783) (Profile.pathBad 0 [997] (by decide +kernel)) (by decide))
  exact extend (b := 762) (w762 z).2.2 lo hi (by decide)

theorem w764 (z : Premises) : Frame 764 450 246 235 := by
  have lo : Wall 764 450 246 := advance (b := 763) (by decide) (by decide) (w763 z).2.1 (by decide) (seed (h := 804) (Profile.pathBad 0 [1008] (by decide +kernel)) (by decide))
  have hi : Wall 764 451 235 := advance (b := 763) (by decide) (by decide) (weaken (E := 451) (w763 z).2.1 (by decide)) (by decide) (seed (h := 781) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 763) (w763 z).2.2 lo hi (by decide)

theorem w765 (z : Premises) : Frame 765 450 256 239 := by
  have lo : Wall 765 450 256 := advance (b := 764) (by decide) (by decide) (w764 z).1 (by decide) (seed (h := 825) (z.2.2.2.1.1.2.1.1) (by decide))
  have hi : Wall 765 451 239 := advance (b := 764) (by decide) (by decide) (w764 z).2.1 (by decide) (seed (h := 790) (Profile.pathBad 0 [1002] (by decide +kernel)) (by decide))
  exact extend (b := 764) (w764 z).2.2 lo hi (by decide)

theorem w766 (z : Premises) : Frame 766 451 254 238 := by
  have lo : Wall 766 451 254 := advance (b := 765) (by decide) (by decide) (w765 z).2.1 (by decide) (seed (h := 821) (Profile.pathBad 0 [1018, 1016] (by decide +kernel)) (by decide))
  have hi : Wall 766 452 238 := advance (b := 765) (by decide) (by decide) (weaken (E := 452) (w765 z).2.1 (by decide)) (by decide) (seed (h := 788) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 765) (w765 z).2.2 lo hi (by decide)

theorem w767 (z : Premises) : Frame 767 452 242 237 := by
  have lo : Wall 767 452 242 := advance (b := 766) (by decide) (by decide) (w766 z).2.1 (by decide) (seed (h := 797) (Profile.pathBad 0 [1007] (by decide +kernel)) (by decide))
  have hi : Wall 767 453 237 := advance (b := 766) (by decide) (by decide) (weaken (E := 453) (w766 z).2.1 (by decide)) (by decide) (seed (h := 786) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 766) (w766 z).2.2 lo hi (by decide)

theorem w768 (z : Premises) : Frame 768 452 253 237 := by
  have lo : Wall 768 452 253 := advance (b := 767) (by decide) (by decide) (w767 z).1 (by decide) (seed (h := 820) (z.2.2.2.1.1.2.1.2.1) (by decide))
  have hi : Wall 768 453 237 := advance (b := 767) (by decide) (by decide) (w767 z).2.1 (by decide) (seed (h := 787) (Profile.pathBad 0 [1003] (by decide +kernel)) (by decide))
  exact extend (b := 767) (w767 z).2.2 lo hi (by decide)

theorem w769 (z : Premises) : Frame 769 453 246 236 := by
  have lo : Wall 769 453 246 := advance (b := 768) (by decide) (by decide) (w768 z).2.1 (by decide) (seed (h := 806) (Profile.pathBad 0 [1013] (by decide +kernel)) (by decide))
  have hi : Wall 769 454 236 := advance (b := 768) (by decide) (by decide) (weaken (E := 454) (w768 z).2.1 (by decide)) (by decide) (seed (h := 785) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 768) (w768 z).2.2 lo hi (by decide)

theorem w770 (z : Premises) : Frame 770 453 257 240 := by
  have lo : Wall 770 453 257 := advance (b := 769) (by decide) (by decide) (w769 z).1 (by decide) (seed (h := 829) (z.2.2.2.1.1.2.1.2.2) (by decide))
  have hi : Wall 770 454 240 := advance (b := 769) (by decide) (by decide) (w769 z).2.1 (by decide) (seed (h := 794) (Profile.pathBad 0 [1008] (by decide +kernel)) (by decide))
  exact extend (b := 769) (w769 z).2.2 lo hi (by decide)

theorem w771 (z : Premises) : Frame 771 454 251 239 := by
  have lo : Wall 771 454 251 := advance (b := 770) (by decide) (by decide) (w770 z).2.1 (by decide) (seed (h := 817) (Profile.pathBad 0 [1020, 1018] (by decide +kernel)) (by decide))
  have hi : Wall 771 455 239 := advance (b := 770) (by decide) (by decide) (weaken (E := 455) (w770 z).2.1 (by decide)) (by decide) (seed (h := 792) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 770) (w770 z).2.2 lo hi (by decide)

theorem w772 (z : Premises) : Frame 772 455 243 238 := by
  have lo : Wall 772 455 243 := advance (b := 771) (by decide) (by decide) (w771 z).2.1 (by decide) (seed (h := 801) (Profile.pathBad 0 [1013] (by decide +kernel)) (by decide))
  have hi : Wall 772 456 238 := advance (b := 771) (by decide) (by decide) (weaken (E := 456) (w771 z).2.1 (by decide)) (by decide) (seed (h := 790) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 771) (w771 z).2.2 lo hi (by decide)

theorem w773 (z : Premises) : Frame 773 455 252 238 := by
  have lo : Wall 773 455 252 := advance (b := 772) (by decide) (by decide) (w772 z).1 (by decide) (seed (h := 820) (z.2.2.2.1.1.2.2.1) (by decide))
  have hi : Wall 773 456 238 := advance (b := 772) (by decide) (by decide) (w772 z).2.1 (by decide) (seed (h := 791) (Profile.pathBad 0 [1009] (by decide +kernel)) (by decide))
  exact extend (b := 772) (w772 z).2.2 lo hi (by decide)

theorem w774 (z : Premises) : Frame 774 456 246 237 := by
  have lo : Wall 774 456 246 := advance (b := 773) (by decide) (by decide) (w773 z).2.1 (by decide) (seed (h := 808) (Profile.pathBad 0 [1018] (by decide +kernel)) (by decide))
  have hi : Wall 774 457 237 := advance (b := 773) (by decide) (by decide) (weaken (E := 457) (w773 z).2.1 (by decide)) (by decide) (seed (h := 789) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 773) (w773 z).2.2 lo hi (by decide)

theorem w775 (z : Premises) : Frame 775 456 259 241 := by
  have lo : Wall 775 456 259 := advance (b := 774) (by decide) (by decide) (w774 z).1 (by decide) (seed (h := 835) (z.2.2.2.1.1.2.2.2.1) (by decide))
  have hi : Wall 775 457 241 := advance (b := 774) (by decide) (by decide) (w774 z).2.1 (by decide) (seed (h := 798) (Profile.pathBad 0 [1014] (by decide +kernel)) (by decide))
  exact extend (b := 774) (w774 z).2.2 lo hi (by decide)

theorem w776 (z : Premises) : Frame 776 457 251 240 := by
  have lo : Wall 776 457 251 := advance (b := 775) (by decide) (by decide) (w775 z).2.1 (by decide) (seed (h := 819) (Profile.pathBad 0 [1025] (by decide +kernel)) (by decide))
  have hi : Wall 776 458 240 := advance (b := 775) (by decide) (by decide) (weaken (E := 458) (w775 z).2.1 (by decide)) (by decide) (seed (h := 796) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 775) (w775 z).2.2 lo hi (by decide)

theorem w777 (z : Premises) : Frame 777 458 243 239 := by
  have lo : Wall 777 458 243 := advance (b := 776) (by decide) (by decide) (w776 z).2.1 (by decide) (seed (h := 803) (Profile.pathBad 0 [1018] (by decide +kernel)) (by decide))
  have hi : Wall 777 459 239 := advance (b := 776) (by decide) (by decide) (weaken (E := 459) (w776 z).2.1 (by decide)) (by decide) (seed (h := 794) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 776) (w776 z).2.2 lo hi (by decide)

theorem w778 (z : Premises) : Frame 778 458 254 239 := by
  have lo : Wall 778 458 254 := advance (b := 777) (by decide) (by decide) (w777 z).1 (by decide) (seed (h := 826) (z.2.2.2.1.1.2.2.2.2) (by decide))
  have hi : Wall 778 459 239 := advance (b := 777) (by decide) (by decide) (w777 z).2.1 (by decide) (seed (h := 795) (Profile.pathBad 0 [1015] (by decide +kernel)) (by decide))
  exact extend (b := 777) (w777 z).2.2 lo hi (by decide)

theorem w779 (z : Premises) : Frame 779 459 247 238 := by
  have lo : Wall 779 459 247 := advance (b := 778) (by decide) (by decide) (w778 z).2.1 (by decide) (seed (h := 812) (Profile.pathBad 0 [1024] (by decide +kernel)) (by decide))
  have hi : Wall 779 460 238 := advance (b := 778) (by decide) (by decide) (weaken (E := 460) (w778 z).2.1 (by decide)) (by decide) (seed (h := 793) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 778) (w778 z).2.2 lo hi (by decide)

theorem w780 (z : Premises) : Frame 780 459 258 241 := by
  have lo : Wall 780 459 258 := advance (b := 779) (by decide) (by decide) (w779 z).1 (by decide) (seed (h := 835) (z.2.2.2.1.2.1.1.1) (by decide))
  have hi : Wall 780 460 241 := advance (b := 779) (by decide) (by decide) (w779 z).2.1 (by decide) (seed (h := 800) (Profile.pathBad 0 [1019] (by decide +kernel)) (by decide))
  exact extend (b := 779) (w779 z).2.2 lo hi (by decide)

theorem w781 (z : Premises) : Frame 781 460 251 240 := by
  have lo : Wall 781 460 251 := advance (b := 780) (by decide) (by decide) (w780 z).2.1 (by decide) (seed (h := 821) (Profile.pathBad 0 [1030] (by decide +kernel)) (by decide))
  have hi : Wall 781 461 240 := advance (b := 780) (by decide) (by decide) (weaken (E := 461) (w780 z).2.1 (by decide)) (by decide) (seed (h := 798) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 780) (w780 z).2.2 lo hi (by decide)

theorem w782 (z : Premises) : Frame 782 460 261 244 := by
  have lo : Wall 782 460 261 := advance (b := 781) (by decide) (by decide) (w781 z).1 (by decide) (seed (h := 842) (z.2.2.2.1.2.1.1.2) (by decide))
  have hi : Wall 782 461 244 := advance (b := 781) (by decide) (by decide) (w781 z).2.1 (by decide) (seed (h := 807) (Profile.pathBad 0 [1024] (by decide +kernel)) (by decide))
  exact extend (b := 781) (w781 z).2.2 lo hi (by decide)

theorem w783 (z : Premises) : Frame 783 461 257 243 := by
  have lo : Wall 783 461 257 := advance (b := 782) (by decide) (by decide) (w782 z).2.1 (by decide) (seed (h := 834) (Profile.pathBad 0 [1038, 1036] (by decide +kernel)) (by decide))
  have hi : Wall 783 462 243 := advance (b := 782) (by decide) (by decide) (weaken (E := 462) (w782 z).2.1 (by decide)) (by decide) (seed (h := 805) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 782) (w782 z).2.2 lo hi (by decide)

theorem w784 (z : Premises) : Frame 784 462 247 242 := by
  have lo : Wall 784 462 247 := advance (b := 783) (by decide) (by decide) (w783 z).2.1 (by decide) (seed (h := 814) (Profile.pathBad 0 [1029] (by decide +kernel)) (by decide))
  have hi : Wall 784 463 242 := advance (b := 783) (by decide) (by decide) (weaken (E := 463) (w783 z).2.1 (by decide)) (by decide) (seed (h := 803) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 783) (w783 z).2.2 lo hi (by decide)

theorem w785 (z : Premises) : Frame 785 462 257 242 := by
  have lo : Wall 785 462 257 := advance (b := 784) (by decide) (by decide) (w784 z).1 (by decide) (seed (h := 835) (z.2.2.2.1.2.1.2.1) (by decide))
  have hi : Wall 785 463 242 := advance (b := 784) (by decide) (by decide) (w784 z).2.1 (by decide) (seed (h := 804) (Profile.pathBad 0 [1025] (by decide +kernel)) (by decide))
  exact extend (b := 784) (w784 z).2.2 lo hi (by decide)

theorem w786 (z : Premises) : Frame 786 463 251 241 := by
  have lo : Wall 786 463 251 := advance (b := 785) (by decide) (by decide) (w785 z).2.1 (by decide) (seed (h := 823) (Profile.pathBad 0 [1035] (by decide +kernel)) (by decide))
  have hi : Wall 786 464 241 := advance (b := 785) (by decide) (by decide) (weaken (E := 464) (w785 z).2.1 (by decide)) (by decide) (seed (h := 802) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 785) (w785 z).2.2 lo hi (by decide)

theorem w787 (z : Premises) : Frame 787 463 263 245 := by
  have lo : Wall 787 463 263 := advance (b := 786) (by decide) (by decide) (w786 z).1 (by decide) (seed (h := 848) (z.2.2.2.1.2.1.2.2.1) (by decide))
  have hi : Wall 787 464 245 := advance (b := 786) (by decide) (by decide) (w786 z).2.1 (by decide) (seed (h := 811) (Profile.pathBad 0 [1030] (by decide +kernel)) (by decide))
  exact extend (b := 786) (w786 z).2.2 lo hi (by decide)

theorem w788 (z : Premises) : Frame 788 464 256 244 := by
  have lo : Wall 788 464 256 := advance (b := 787) (by decide) (by decide) (w787 z).2.1 (by decide) (seed (h := 834) (Profile.pathBad 0 [1042] (by decide +kernel)) (by decide))
  have hi : Wall 788 465 244 := advance (b := 787) (by decide) (by decide) (weaken (E := 465) (w787 z).2.1 (by decide)) (by decide) (seed (h := 809) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 787) (w787 z).2.2 lo hi (by decide)

theorem w789 (z : Premises) : Frame 789 465 248 243 := by
  have lo : Wall 789 465 248 := advance (b := 788) (by decide) (by decide) (w788 z).2.1 (by decide) (seed (h := 818) (Profile.pathBad 0 [1035] (by decide +kernel)) (by decide))
  have hi : Wall 789 466 243 := advance (b := 788) (by decide) (by decide) (weaken (E := 466) (w788 z).2.1 (by decide)) (by decide) (seed (h := 807) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 788) (w788 z).2.2 lo hi (by decide)

theorem w790 (z : Premises) : Frame 790 465 258 243 := by
  have lo : Wall 790 465 258 := advance (b := 789) (by decide) (by decide) (w789 z).1 (by decide) (seed (h := 839) (z.2.2.2.1.2.1.2.2.2) (by decide))
  have hi : Wall 790 466 243 := advance (b := 789) (by decide) (by decide) (w789 z).2.1 (by decide) (seed (h := 808) (Profile.pathBad 0 [1031] (by decide +kernel)) (by decide))
  exact extend (b := 789) (w789 z).2.2 lo hi (by decide)

theorem w791 (z : Premises) : Frame 791 466 251 242 := by
  have lo : Wall 791 466 251 := advance (b := 790) (by decide) (by decide) (w790 z).2.1 (by decide) (seed (h := 825) (Profile.pathBad 0 [1040] (by decide +kernel)) (by decide))
  have hi : Wall 791 467 242 := advance (b := 790) (by decide) (by decide) (weaken (E := 467) (w790 z).2.1 (by decide)) (by decide) (seed (h := 806) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 790) (w790 z).2.2 lo hi (by decide)

theorem w792 (z : Premises) : Frame 792 466 264 246 := by
  have lo : Wall 792 466 264 := advance (b := 791) (by decide) (by decide) (w791 z).1 (by decide) (seed (h := 852) (z.2.2.2.1.2.2.1.1) (by decide))
  have hi : Wall 792 467 246 := advance (b := 791) (by decide) (by decide) (w791 z).2.1 (by decide) (seed (h := 815) (Profile.pathBad 0 [1036] (by decide +kernel)) (by decide))
  exact extend (b := 791) (w791 z).2.2 lo hi (by decide)

theorem w793 (z : Premises) : Frame 793 467 255 245 := by
  have lo : Wall 793 467 255 := advance (b := 792) (by decide) (by decide) (w792 z).2.1 (by decide) (seed (h := 834) (Profile.pathBad 0 [1046] (by decide +kernel)) (by decide))
  have hi : Wall 793 468 245 := advance (b := 792) (by decide) (by decide) (weaken (E := 468) (w792 z).2.1 (by decide)) (by decide) (seed (h := 813) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 792) (w792 z).2.2 lo hi (by decide)

theorem w794 (z : Premises) : Frame 794 468 248 244 := by
  have lo : Wall 794 468 248 := advance (b := 793) (by decide) (by decide) (w793 z).2.1 (by decide) (seed (h := 820) (Profile.pathBad 0 [1040] (by decide +kernel)) (by decide))
  have hi : Wall 794 469 244 := advance (b := 793) (by decide) (by decide) (weaken (E := 469) (w793 z).2.1 (by decide)) (by decide) (seed (h := 811) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 793) (w793 z).2.2 lo hi (by decide)

theorem w795 (z : Premises) : Frame 795 468 262 244 := by
  have lo : Wall 795 468 262 := advance (b := 794) (by decide) (by decide) (w794 z).1 (by decide) (seed (h := 849) (Profile.pathBad 0 [1055, 1053] (by decide +kernel)) (by decide))
  have hi : Wall 795 469 244 := advance (b := 794) (by decide) (by decide) (w794 z).2.1 (by decide) (seed (h := 812) (Profile.pathBad 0 [1037] (by decide +kernel)) (by decide))
  exact extend (b := 794) (w794 z).2.2 lo hi (by decide)

theorem w796 (z : Premises) : Frame 796 469 252 243 := by
  have lo : Wall 796 469 252 := advance (b := 795) (by decide) (by decide) (w795 z).2.1 (by decide) (seed (h := 829) (Profile.pathBad 0 [1046] (by decide +kernel)) (by decide))
  have hi : Wall 796 470 243 := advance (b := 795) (by decide) (by decide) (weaken (E := 470) (w795 z).2.1 (by decide)) (by decide) (seed (h := 810) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 795) (w795 z).2.2 lo hi (by decide)

theorem w797 (z : Premises) : Frame 797 469 262 246 := by
  have lo : Wall 797 469 262 := advance (b := 796) (by decide) (by decide) (w796 z).1 (by decide) (seed (h := 850) (z.2.2.2.1.2.2.1.2.1) (by decide))
  have hi : Wall 797 470 246 := advance (b := 796) (by decide) (by decide) (w796 z).2.1 (by decide) (seed (h := 817) (Profile.pathBad 0 [1041] (by decide +kernel)) (by decide))
  exact extend (b := 796) (w796 z).2.2 lo hi (by decide)

theorem w798 (z : Premises) : Frame 798 470 255 245 := by
  have lo : Wall 798 470 255 := advance (b := 797) (by decide) (by decide) (w797 z).2.1 (by decide) (seed (h := 836) (Profile.pathBad 0 [1051] (by decide +kernel)) (by decide))
  have hi : Wall 798 471 245 := advance (b := 797) (by decide) (by decide) (weaken (E := 471) (w797 z).2.1 (by decide)) (by decide) (seed (h := 815) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 797) (w797 z).2.2 lo hi (by decide)

theorem w799 (z : Premises) : Frame 799 470 267 249 := by
  have lo : Wall 799 470 267 := advance (b := 798) (by decide) (by decide) (w798 z).1 (by decide) (seed (h := 861) (z.2.2.2.1.2.2.1.2.2) (by decide))
  have hi : Wall 799 471 249 := advance (b := 798) (by decide) (by decide) (w798 z).2.1 (by decide) (seed (h := 824) (Profile.pathBad 0 [1046] (by decide +kernel)) (by decide))
  exact extend (b := 798) (w798 z).2.2 lo hi (by decide)

theorem w800 (z : Premises) : Frame 800 471 261 248 := by
  have lo : Wall 800 471 261 := advance (b := 799) (by decide) (by decide) (w799 z).2.1 (by decide) (seed (h := 849) (Profile.pathBad 0 [1059] (by decide +kernel)) (by decide))
  have hi : Wall 800 472 248 := advance (b := 799) (by decide) (by decide) (weaken (E := 472) (w799 z).2.1 (by decide)) (by decide) (seed (h := 822) (Profile.cap (by decide +kernel)) (by decide))
  exact extend (b := 799) (w799 z).2.2 lo hi (by decide)
end GroupCutoff.Strategy.Sweep
