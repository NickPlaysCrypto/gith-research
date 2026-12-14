import ExtendWall
import PlusCell0
import PlusCell1
import PlusCell2
import PlusCell3
import PlusCell4
import PlusCell5
namespace GroupCutoff.Strategy.Fast.Plus
open Profile Beyond
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Chunk0
def v5 : Profile := (.node (.one 3) (.one 0))
def v8 : Profile := (.node (.one 1) (.one 1))
def v30 : Profile := (.node (.node (.one 1028) (.one 3)) v5)
def v31 : Profile := (.node (.one 1031) (.one 3))
def v32 : Profile := (.node (.one 0) (.one 0))
def v33 : Profile := (.node v5 v32)
def v37 : Profile := (.node (.one 1005) (.one 3))
def v39 : Profile := (.node (.one 1008) (.one 3))
def v43 : Profile := (.node (.one 2) (.one 1))
def v47 : Profile := (.node (.node (.one 983) (.one 3)) v5)
def v55 : Profile := (.node (.node (.one 960) (.one 3)) v5)
def v63 : Profile := (.node (.node (.one 938) (.one 3)) v5)
def v80 : Profile := (.node (.node (.node (.one 889) (.one 3)) v5) v33)
def v82 : Profile := (.node (.node (.one 892) (.one 3)) v5)
def v86 : Profile := (.node v32 v32)
def v87 : Profile := (.node v33 v86)
def v91 : Profile := (.node (.one 2) (.one 0))
def v93 : Profile := (.node (.one 1) (.one 0))
def v94 : Profile := (.node v91 v93)
def v98 : Profile := (.node v43 v32)
def v107 : Profile := (.node (.node (.node (.one 866) (.one 3)) v5) v33)
def v108 : Profile := (.node (.node (.one 869) (.one 3)) v5)
def v127 : Profile := (.node (.node (.node (.one 844) (.one 3)) v5) v33)
def v128 : Profile := (.node (.node (.one 847) (.one 3)) v5)
def v147 : Profile := (.node (.node (.node (.one 822) (.one 3)) v5) v33)
def v149 : Profile := (.node (.node (.one 825) (.one 3)) v5)
def v171 : Profile := (.node v8 v93)
def v182 : Profile := (.node (.node (.node (.one 774) (.one 3)) v5) v33)
def v186 : Profile := (.node (.node (.node (.one 777) (.one 3)) v5) v33)
def v192 : Profile := (.node (.node (.one 780) (.one 3)) v5)
def v193 : Profile := (.node v86 v86)
def v194 : Profile := (.node v87 v193)
def v210 : Profile := (.node (.node (.one 754) (.one 3)) v5)
def v214 : Profile := (.node (.node (.node (.node (.one 751) (.one 3)) v5) v33) v87)
def v221 : Profile := (.node (.node (.one 757) (.one 3)) v5)
def v229 : Profile := (.node v91 v32)
def v231 : Profile := (.node v93 v32)
def v232 : Profile := (.node v229 v231)
def v239 : Profile := (.node v98 v86)
def v257 : Profile := (.node (.node (.node (.one 729) (.one 3)) v5) v33)
def v261 : Profile := (.node (.node (.node (.one 732) (.one 3)) v5) v33)
def v267 : Profile := (.node (.node (.one 735) (.one 3)) v5)
def v302 : Profile := (.node (.node (.node (.one 707) (.one 3)) v5) v33)
def v306 : Profile := (.node (.node (.node (.one 710) (.one 3)) v5) v33)
def v338 : Profile := (.node (.node (.node (.node (.one 685) (.one 3)) v5) v33) v87)
def v341 : Profile := (.node (.node (.one 688) (.one 3)) v5)
def v373 : Profile := (.node (.node (.one 666) (.one 3)) v5)
def v402 : Profile := (.node (.node (.node (.node (.one 636) (.one 3)) v5) v33) v87)
def v405 : Profile := (.node (.node (.node (.one 639) (.one 3)) v5) v33)
def v411 : Profile := (.node (.node (.one 642) (.one 3)) v5)
def v426 : Profile := (.node (.node (.one 643) (.one 3)) v91)
def v432 : Profile := (.node (.node (.one 645) (.one 3)) v5)
def v438 : Profile := (.node (.one 645) (.one 0))
def v449 : Profile := (.node v93 v93)
def v450 : Profile := (.node v449 v231)
def v457 : Profile := (.node v8 v32)
def v458 : Profile := (.node v457 v86)
def v459 : Profile := (.node v458 v193)
def v464 : Profile := (.node v231 v231)
def v473 : Profile := (.node (.one 0) (.one 1))
def v477 : Profile := (.node v473 v93)
def v483 : Profile := (.node v171 v86)
def v509 : Profile := (.node (.node (.node (.node (.one 614) (.one 3)) v5) v33) v87)
def v512 : Profile := (.node (.node (.one 617) (.one 3)) v5)
def v518 : Profile := (.node (.node (.one 620) (.one 3)) v91)
def v521 : Profile := (.node (.node (.node (.one 620) (.one 3)) v5) v33)
def v531 : Profile := (.node (.node (.one 623) (.one 3)) v5)
def v533 : Profile := (.node v194 (.node v193 v193))
def v539 : Profile := (.node v229 v86)
def v541 : Profile := (.node v231 v86)
def v542 : Profile := (.node v539 v541)
def v545 : Profile := (.node (.node (.one 620) (.one 0)) v5)
def v550 : Profile := (.node v239 v193)
def v557 : Profile := (.node (.one 623) (.one 0))
def v609 : Profile := (.node (.node (.node (.node (.one 591) (.one 3)) v5) v33) v87)
def v611 : Profile := (.node (.node (.one 594) (.one 3)) v5)
def v618 : Profile := (.node (.node (.one 597) (.one 3)) v91)
def v621 : Profile := (.node (.node (.node (.one 597) (.one 3)) v5) v33)
def v631 : Profile := (.node (.node (.one 600) (.one 3)) v5)
def v640 : Profile := (.node (.node (.one 597) (.one 0)) v5)
def v685 : Profile := (.node v457 v231)
def v720 : Profile := (.node (.node (.node (.node (.node (.one 570) (.one 3)) v5) v33) v87) v194)
def v722 : Profile := (.node (.node (.one 573) (.one 3)) v5)
def v731 : Profile := (.node (.node (.node (.one 576) (.one 3)) v5) v33)
def v741 : Profile := (.node (.node (.one 579) (.one 3)) v5)
def v756 : Profile := (.node (.node (.one 576) (.one 0)) v5)
def v767 : Profile := (.node (.one 579) (.one 0))
def v775 : Profile := (.node v483 v193)
def v791 : Profile := (.node v541 v541)
def v800 : Profile := (.node (.one 580) (.one 0))
def v814 : Profile := (.node v477 v86)
def v819 : Profile := (.node (.one 581) (.one 0))
def v838 : Profile := (.node (.node (.one 582) (.one 0)) v32)
def v868 : Profile := (.node (.node (.node (.node (.node (.one 547) (.one 3)) v5) v33) v87) v194)
def v870 : Profile := (.node (.node (.one 550) (.one 3)) v5)
def v879 : Profile := (.node (.node (.node (.one 553) (.one 3)) v5) v33)
def v889 : Profile := (.node (.node (.one 556) (.one 3)) v5)
def v904 : Profile := (.node (.node (.one 553) (.one 0)) v5)
def v915 : Profile := (.node (.one 556) (.one 0))
def v946 : Profile := (.node (.one 557) (.one 0))
def v964 : Profile := (.node (.one 558) (.one 0))
def v983 : Profile := (.node (.node (.one 559) (.one 0)) v32)
def v1013 : Profile := (.node (.node (.node (.node (.node (.one 525) (.one 3)) v5) v33) v87) v194)
def v1015 : Profile := (.node (.node (.one 528) (.one 3)) v5)
def v1027 : Profile := (.node (.node (.node (.one 531) (.one 3)) v5) v33)
def v1037 : Profile := (.node (.node (.one 534) (.one 3)) v5)
def v1052 : Profile := (.node (.node (.one 531) (.one 0)) v5)
def v1062 : Profile := (.node (.node (.one 532) (.one 0)) v5)
def v1071 : Profile := (.node (.one 534) (.one 0))
def v1080 : Profile := (.node v1071 v32)
def v1086 : Profile := (.node (.one 535) (.one 0))
def v1117 : Profile := (.node (.node v1071 v473) (.node v473 v32))
def v1122 : Profile := (.node (.node v1086 v473) (.node v473 v32))
def v1144 : Profile := (.node (.one 536) (.one 0))
def v1160 : Profile := (.node (.node (.one 537) (.one 0)) v32)
def v1184 : Profile := (.node (.node (.one 1067) (.one 3)) v5)
def v1190 : Profile := (.node (.node (.one 1044) (.one 3)) v5)
def v1201 : Profile := (.node (.node (.node (.node (.node (.one 503) (.one 3)) v5) v33) v87) v194)
def v1205 : Profile := (.node (.node (.node (.node (.one 506) (.one 3)) v5) v33) v87)
def v1209 : Profile := (.node (.node (.one 507) (.one 3)) v5)
def v1229 : Profile := (.node (.node (.one 511) (.one 2)) v91)
def v1270 : Profile := (.node (.node (.one 1021) (.one 3)) v5)
def v1278 : Profile := (.node (.node (.one 999) (.one 3)) v5)
def v1288 : Profile := (.node (.node (.node (.node (.node (.one 477) (.one 3)) v5) v33) v87) v194)
end Chunk0
theorem z0 : Bad 309 1005 (.one 1254) := pathBad 0 [1252] (by decide +kernel)
theorem z1 : Bad 308 1003 (.one 1253) := pathBad 0 [1251] (by decide +kernel)
theorem z2 : Bad 309 1005 (.node (.one 1253) (.one 3)) := PlusCell0.vfy2 z1
theorem z3 : Bad 309 1006 (.one 1256) := PlusCell0.vfy3 z0 z2
theorem z4 : Bad 304 988 (.one 1232) := pathBad 0 [1230] (by decide +kernel)
theorem z5 : Bad 303 986 (.one 1231) := pathBad 0 [1229] (by decide +kernel)
theorem z6 : Bad 304 988 (.node (.one 1231) (.one 3)) := PlusCell0.vfy6 z5
theorem z7 : Bad 304 989 (.one 1234) := PlusCell0.vfy7 z4 z6
theorem z8 : Bad 298 969 (.one 1209) := localOfWall (d := 298) (Sweep.w911 Fast.proved).1 (by decide)
theorem z9 : Bad 298 969 (.node (.one 1208) (.one 3)) := PlusCell0.vfy9
theorem z10 : Bad 298 970 (.one 1211) := PlusCell0.vfy10 z8 z9
theorem z11 : Bad 293 951 (.one 1185) := localOfWall (d := 293) (Sweep.w892 Fast.proved).1 (by decide)
theorem z12 : Bad 292 949 (.one 1184) := localOfWall (d := 292) (Sweep.w892 Fast.proved).1 (by decide)
theorem z13 : Bad 293 951 (.node (.one 1184) (.one 3)) := PlusCell0.vfy13 z12
theorem z14 : Bad 293 952 (.one 1187) := PlusCell0.vfy14 z11 z13
theorem z15 : Bad 293 951 (.node (.node (.one 1183) (.one 3)) Chunk0.v5) := PlusCell0.vfy15
theorem z16 : Bad 293 951 (.node (.node (.one 1185) (.one 2)) Chunk0.v8) := PlusCell0.vfy16
theorem z17 : Bad 293 952 (.node (.one 1186) (.one 3)) := PlusCell0.vfy17 z13 z15 z16
theorem z18 : Bad 293 953 (.one 1189) := PlusCell0.vfy18 z14 z17
theorem z19 : Bad 290 939 (.one 1167) := localOfWall (d := 290) (Sweep.w877 Fast.proved).1 (by decide)
theorem z20 : Bad 289 937 (.one 1166) := localOfWall (d := 289) (Sweep.w877 Fast.proved).1 (by decide)
theorem z21 : Bad 288 935 (.one 1165) := localOfWall (d := 288) (Sweep.w877 Fast.proved).1 (by decide)
theorem z22 : Bad 290 938 (.node (.node (.one 1163) (.one 3)) Chunk0.v5) := PlusCell0.vfy22 z21
theorem z23 : Bad 290 939 (.node (.one 1166) (.one 3)) := PlusCell0.vfy23 z20 z22
theorem z24 : Bad 290 940 (.one 1169) := PlusCell0.vfy24 z19 z23
theorem z25 : Bad 287 926 (.one 1147) := localOfWall (d := 287) (Sweep.w860 Fast.proved).1 (by decide)
theorem z26 : Bad 286 924 (.one 1146) := localOfWall (d := 286) (Sweep.w860 Fast.proved).1 (by decide)
theorem z27 : Bad 285 922 (.one 1145) := localOfWall (d := 285) (Sweep.w860 Fast.proved).1 (by decide)
theorem z28 : Bad 287 925 (.node (.node (.one 1143) (.one 3)) Chunk0.v5) := PlusCell0.vfy28 z27
theorem z29 : Bad 287 926 (.node (.one 1146) (.one 3)) := PlusCell0.vfy29 z26 z28
theorem z30 : Bad 287 927 (.one 1149) := PlusCell0.vfy30 z25 z29
theorem z31 : Bad 282 909 (.one 1125) := localOfWall (d := 282) (Sweep.w843 Fast.proved).1 (by decide)
theorem z32 : Bad 281 907 (.one 1124) := localOfWall (d := 281) (Sweep.w843 Fast.proved).1 (by decide)
theorem z33 : Bad 280 905 (.one 1123) := localOfWall (d := 280) (Sweep.w843 Fast.proved).1 (by decide)
theorem z34 : Bad 282 908 (.node (.node (.one 1121) (.one 3)) Chunk0.v5) := PlusCell0.vfy34 z33
theorem z35 : Bad 282 909 (.node (.one 1124) (.one 3)) := PlusCell0.vfy35 z32 z34
theorem z36 : Bad 282 910 (.one 1127) := PlusCell0.vfy36 z31 z35
theorem z37 : Bad 276 890 (.one 1102) := localOfWall (d := 276) (Sweep.w826 Fast.proved).1 (by decide)
theorem z38 : Bad 275 888 (.one 1101) := localOfWall (d := 275) (Sweep.w826 Fast.proved).1 (by decide)
theorem z39 : Bad 274 886 (.one 1100) := localOfWall (d := 274) (Sweep.w826 Fast.proved).1 (by decide)
theorem z40 : Bad 276 889 (.node (.node (.one 1098) (.one 3)) Chunk0.v5) := PlusCell0.vfy40 z39
theorem z41 : Bad 276 890 (.node (.one 1101) (.one 3)) := PlusCell0.vfy41 z38 z40
theorem z42 : Bad 276 891 (.one 1104) := PlusCell0.vfy42 z37 z41
theorem z43 : Bad 270 871 (.one 1079) := localOfWall (d := 270) (Sweep.w809 Fast.proved).1 (by decide)
theorem z44 : Bad 269 869 (.one 1078) := localOfWall (d := 269) (Sweep.w809 Fast.proved).1 (by decide)
theorem z45 : Bad 268 867 (.one 1077) := localOfWall (d := 268) (Sweep.w809 Fast.proved).1 (by decide)
theorem z46 : Bad 270 870 (.node (.node (.one 1075) (.one 3)) Chunk0.v5) := PlusCell0.vfy46 z45
theorem z47 : Bad 270 871 (.node (.one 1078) (.one 3)) := PlusCell0.vfy47 z44 z46
theorem z48 : Bad 270 872 (.one 1081) := PlusCell0.vfy48 z43 z47
theorem z49 : Bad 266 856 (.one 1058) := localOfWall (d := 266) (Sweep.w792 Fast.proved).1 (by decide)
theorem z50 : Bad 265 854 (.one 1057) := localOfWall (d := 265) (Sweep.w792 Fast.proved).1 (by decide)
theorem z51 : Bad 264 852 (.one 1056) := Fast.z9554
theorem z52 : Bad 266 855 (.node (.node (.one 1054) (.one 3)) Chunk0.v5) := PlusCell0.vfy52 z51
theorem z53 : Bad 266 856 (.node (.one 1057) (.one 3)) := PlusCell0.vfy53 z50 z52
theorem z54 : Bad 266 857 (.one 1060) := PlusCell0.vfy54 z49 z53
theorem z55 : Bad 260 837 (.one 1035) := localOfWall (d := 260) (Sweep.w775 Fast.proved).1 (by decide)
theorem z56 : Bad 259 835 (.one 1034) := Fast.z9502
theorem z57 : Bad 258 832 (.one 1031) := Fast.z9498
theorem z58 : Bad 257 830 (.one 1030) := Fast.z9497
theorem z59 : Bad 259 833 Chunk0.v30 := PlusCell0.vfy59 z58
theorem z60 : Bad 259 834 Chunk0.v31 := PlusCell0.vfy60 z57 z59
theorem z61 : Bad 260 835 (.node Chunk0.v30 Chunk0.v33) := PlusCell0.vfy61 z59
theorem z62 : Bad 260 836 (.node Chunk0.v31 Chunk0.v5) := PlusCell0.vfy62 z60 z61
theorem z63 : Bad 260 837 (.node (.one 1034) (.one 3)) := PlusCell0.vfy63 z56 z62
theorem z64 : Bad 260 838 (.one 1037) := PlusCell0.vfy64 z55 z63
theorem z65 : Bad 254 818 (.one 1012) := localOfWall (d := 254) (Sweep.w758 Fast.proved).1 (by decide)
theorem z66 : Bad 253 816 (.one 1011) := Fast.z9420
theorem z67 : Bad 252 813 (.one 1008) := Fast.z9416
theorem z68 : Bad 251 811 (.one 1007) := Fast.z9415
theorem z69 : Bad 253 814 (.node Chunk0.v37 Chunk0.v5) := PlusCell0.vfy69 z68
theorem z70 : Bad 253 815 Chunk0.v39 := PlusCell0.vfy70 z67 z69
theorem z71 : Bad 254 816 (.node (.node Chunk0.v37 Chunk0.v5) Chunk0.v33) := PlusCell0.vfy71 z69
theorem z72 : Bad 254 817 (.node Chunk0.v39 Chunk0.v5) := PlusCell0.vfy72 z70 z71
theorem z73 : Bad 254 817 (.node (.node (.one 1009) (.one 2)) Chunk0.v43) := PlusCell0.vfy73 z66
theorem z74 : Bad 254 818 (.node (.one 1011) (.one 3)) := PlusCell0.vfy74 z66 z72 z73
theorem z75 : Bad 254 819 (.one 1014) := PlusCell0.vfy75 z65 z74
theorem z76 : Bad 249 801 (.one 990) := localOfWall (d := 249) (Sweep.w741 Fast.proved).1 (by decide)
theorem z77 : Bad 248 799 (.one 989) := localOfWall (d := 248) (Sweep.w741 Fast.proved).1 (by decide)
theorem z78 : Bad 247 797 (.one 988) := Fast.z9359
theorem z79 : Bad 246 794 (.one 985) := Fast.z9355
theorem z80 : Bad 248 797 Chunk0.v47 := PlusCell0.vfy80 z79
theorem z81 : Bad 249 799 (.node Chunk0.v47 Chunk0.v33) := PlusCell0.vfy81 z80
theorem z82 : Bad 249 800 (.node (.node (.one 986) (.one 3)) Chunk0.v5) := PlusCell0.vfy82 z78 z81
theorem z83 : Bad 249 800 (.node (.node (.one 987) (.one 2)) Chunk0.v43) := PlusCell0.vfy83 z77
theorem z84 : Bad 249 801 (.node (.one 989) (.one 3)) := PlusCell0.vfy84 z77 z82 z83
theorem z85 : Bad 249 802 (.one 992) := PlusCell0.vfy85 z76 z84
theorem z86 : Bad 243 782 (.one 967) := localOfWall (d := 243) (Sweep.w724 Fast.proved).1 (by decide)
theorem z87 : Bad 242 780 (.one 966) := Fast.z9311
theorem z88 : Bad 241 777 (.one 963) := Fast.z9307
theorem z89 : Bad 240 775 (.one 962) := Fast.z9304
theorem z90 : Bad 242 778 Chunk0.v55 := PlusCell0.vfy90 z89
theorem z91 : Bad 242 779 (.node (.one 963) (.one 3)) := PlusCell0.vfy91 z88 z90
theorem z92 : Bad 243 780 (.node Chunk0.v55 Chunk0.v33) := PlusCell0.vfy92 z90
theorem z93 : Bad 243 781 (.node (.node (.one 963) (.one 3)) Chunk0.v5) := PlusCell0.vfy93 z91 z92
theorem z94 : Bad 243 781 (.node (.node (.one 964) (.one 2)) Chunk0.v43) := PlusCell0.vfy94 z87
theorem z95 : Bad 243 782 (.node (.one 966) (.one 3)) := PlusCell0.vfy95 z87 z93 z94
theorem z96 : Bad 243 783 (.one 969) := PlusCell0.vfy96 z86 z95
theorem z97 : Bad 238 765 (.one 945) := localOfWall (d := 238) (Sweep.w707 Fast.proved).1 (by decide)
theorem z98 : Bad 237 763 (.one 944) := localOfWall (d := 237) (Sweep.w707 Fast.proved).1 (by decide)
theorem z99 : Bad 236 761 (.one 943) := Fast.z9752
theorem z100 : Bad 235 758 (.one 940) := Fast.z9246
theorem z101 : Bad 237 761 Chunk0.v63 := PlusCell0.vfy101 z100
theorem z102 : Bad 238 763 (.node Chunk0.v63 Chunk0.v33) := PlusCell0.vfy102 z101
theorem z103 : Bad 238 764 (.node (.node (.one 941) (.one 3)) Chunk0.v5) := PlusCell0.vfy103 z99 z102
theorem z104 : Bad 238 764 (.node (.node (.one 942) (.one 2)) Chunk0.v43) := PlusCell0.vfy104 z98
theorem z105 : Bad 238 765 (.node (.one 944) (.one 3)) := PlusCell0.vfy105 z98 z103 z104
theorem z106 : Bad 238 766 (.one 947) := PlusCell0.vfy106 z97 z105
theorem z107 : Bad 233 748 (.one 923) := localOfWall (d := 233) (Sweep.w690 Fast.proved).1 (by decide)
theorem z108 : Bad 232 746 (.one 922) := localOfWall (d := 232) (Sweep.w690 Fast.proved).1 (by decide)
theorem z109 : Bad 231 744 (.one 921) := localOfWall (d := 231) (Sweep.w690 Fast.proved).1 (by decide)
theorem z110 : Bad 230 742 (.one 920) := Fast.z9175
theorem z111 : Bad 233 746 (.node (.node (.node (.one 916) (.one 3)) Chunk0.v5) Chunk0.v33) := PlusCell0.vfy111 z110
theorem z112 : Bad 233 747 (.node (.node (.one 919) (.one 3)) Chunk0.v5) := PlusCell0.vfy112 z109 z111
theorem z113 : Bad 233 747 (.node (.node (.one 920) (.one 2)) Chunk0.v43) := PlusCell0.vfy113 z108
theorem z114 : Bad 233 748 (.node (.one 922) (.one 3)) := PlusCell0.vfy114 z108 z112 z113
theorem z115 : Bad 233 749 (.one 925) := PlusCell0.vfy115 z107 z114
theorem z116 : Bad 226 727 (.one 899) := localOfWall (d := 226) (Sweep.w673 Fast.proved).1 (by decide)
theorem z117 : Bad 225 725 (.one 898) := Fast.z9068
theorem z118 : Bad 224 722 (.one 895) := Fast.z9060
theorem z119 : Bad 223 720 (.one 894) := Fast.z9057
theorem z120 : Bad 225 722 Chunk0.v80 := PlusCell0.vfy120
theorem z121 : Bad 225 723 Chunk0.v82 := PlusCell0.vfy121 z119 z120
theorem z122 : Bad 225 723 (.node (.node (.one 893) (.one 2)) Chunk0.v43) := PlusCell0.vfy122 z118
theorem z123 : Bad 225 724 (.node (.one 895) (.one 3)) := PlusCell0.vfy123 z118 z121 z122
theorem z124 : Bad 226 724 (.node Chunk0.v80 Chunk0.v87) := PlusCell0.vfy124 z120
theorem z125 : Bad 226 725 (.node Chunk0.v82 Chunk0.v33) := PlusCell0.vfy125 z121 z124
theorem z126 : Bad 226 725 (.node (.node (.node (.one 893) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy126 z122 z123
theorem z127 : Bad 226 725 (.node (.node (.node (.one 895) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell0.vfy127 z123
theorem z128 : Bad 226 726 (.node (.node (.one 895) (.one 3)) Chunk0.v5) := PlusCell0.vfy128 z123 z125 z126 z127
theorem z129 : Bad 226 726 (.node (.node (.one 896) (.one 2)) Chunk0.v43) := PlusCell0.vfy129 z117 z126
theorem z130 : Bad 226 727 (.node (.one 898) (.one 3)) := PlusCell0.vfy130 z117 z128 z129
theorem z131 : Bad 226 728 (.one 901) := PlusCell0.vfy131 z116 z130
theorem z132 : Bad 220 708 (.one 876) := localOfWall (d := 220) (Sweep.w656 Fast.proved).1 (by decide)
theorem z133 : Bad 219 706 (.one 875) := Fast.z8973
theorem z134 : Bad 218 703 (.one 872) := Fast.z8958
theorem z135 : Bad 217 700 (.one 868) := Fast.z8955
theorem z136 : Bad 218 702 (.node (.one 869) (.one 3)) := PlusCell0.vfy136 z135
theorem z137 : Bad 219 703 Chunk0.v107 := PlusCell0.vfy137
theorem z138 : Bad 219 704 Chunk0.v108 := PlusCell0.vfy138 z136 z137
theorem z139 : Bad 219 704 (.node (.node (.one 870) (.one 2)) Chunk0.v43) := PlusCell0.vfy139 z134
theorem z140 : Bad 219 705 (.node (.one 872) (.one 3)) := PlusCell0.vfy140 z134 z138 z139
theorem z141 : Bad 220 705 (.node Chunk0.v107 Chunk0.v87) := PlusCell0.vfy141 z137
theorem z142 : Bad 220 706 (.node Chunk0.v108 Chunk0.v33) := PlusCell0.vfy142 z138 z141
theorem z143 : Bad 220 706 (.node (.node (.node (.one 870) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy143 z139 z140
theorem z144 : Bad 220 706 (.node (.node (.node (.one 872) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell0.vfy144 z140
theorem z145 : Bad 220 707 (.node (.node (.one 872) (.one 3)) Chunk0.v5) := PlusCell0.vfy145 z140 z142 z143 z144
theorem z146 : Bad 220 707 (.node (.node (.one 873) (.one 2)) Chunk0.v43) := PlusCell0.vfy146 z133 z143
theorem z147 : Bad 220 708 (.node (.one 875) (.one 3)) := PlusCell0.vfy147 z133 z145 z146
theorem z148 : Bad 220 709 (.one 878) := PlusCell0.vfy148 z132 z147
theorem z149 : Bad 215 691 (.one 854) := localOfWall (d := 215) (Sweep.w639 Fast.proved).1 (by decide)
theorem z150 : Bad 214 689 (.one 853) := Fast.z8877
theorem z151 : Bad 213 686 (.one 850) := Fast.z8866
theorem z152 : Bad 212 683 (.one 846) := Fast.z8863
theorem z153 : Bad 213 685 (.node (.one 847) (.one 3)) := PlusCell0.vfy153 z152
theorem z154 : Bad 214 686 Chunk0.v127 := PlusCell0.vfy154
theorem z155 : Bad 214 687 Chunk0.v128 := PlusCell0.vfy155 z153 z154
theorem z156 : Bad 214 687 (.node (.node (.one 848) (.one 2)) Chunk0.v43) := PlusCell0.vfy156 z151
theorem z157 : Bad 214 688 (.node (.one 850) (.one 3)) := PlusCell0.vfy157 z151 z155 z156
theorem z158 : Bad 215 688 (.node Chunk0.v127 Chunk0.v87) := PlusCell0.vfy158 z154
theorem z159 : Bad 215 689 (.node Chunk0.v128 Chunk0.v33) := PlusCell0.vfy159 z155 z158
theorem z160 : Bad 215 689 (.node (.node (.node (.one 848) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy160 z156 z157
theorem z161 : Bad 215 689 (.node (.node (.node (.one 850) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell0.vfy161 z157
theorem z162 : Bad 215 690 (.node (.node (.one 850) (.one 3)) Chunk0.v5) := PlusCell0.vfy162 z157 z159 z160 z161
theorem z163 : Bad 215 690 (.node (.node (.one 851) (.one 2)) Chunk0.v43) := PlusCell0.vfy163 z150 z160
theorem z164 : Bad 215 691 (.node (.one 853) (.one 3)) := PlusCell0.vfy164 z150 z162 z163
theorem z165 : Bad 215 692 (.one 856) := PlusCell0.vfy165 z149 z164
theorem z166 : Bad 210 674 (.one 832) := localOfWall (d := 210) (Sweep.w622 Fast.proved).1 (by decide)
theorem z167 : Bad 209 672 (.one 831) := Fast.z8768
theorem z168 : Bad 208 670 (.one 830) := Fast.z8767
theorem z169 : Bad 207 667 (.one 827) := Fast.z8756
theorem z170 : Bad 206 664 (.one 823) := Fast.z8753
theorem z171 : Bad 207 666 (.node (.one 824) (.one 3)) := PlusCell0.vfy171 z170
theorem z172 : Bad 209 669 Chunk0.v147 := PlusCell0.vfy172 z171
theorem z173 : Bad 209 670 Chunk0.v149 := PlusCell0.vfy173 z169 z172
theorem z174 : Bad 210 671 (.node Chunk0.v147 Chunk0.v87) := PlusCell0.vfy174 z172
theorem z175 : Bad 210 672 (.node Chunk0.v149 Chunk0.v33) := PlusCell0.vfy175 z173 z174
theorem z176 : Bad 210 672 (.node (.node (.node (.one 826) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy176 z168
theorem z177 : Bad 210 673 (.node (.node (.one 828) (.one 3)) Chunk0.v5) := PlusCell0.vfy177 z168 z175 z176
theorem z178 : Bad 210 673 (.node (.node (.one 829) (.one 2)) Chunk0.v43) := PlusCell0.vfy178 z167 z176
theorem z179 : Bad 210 674 (.node (.one 831) (.one 3)) := PlusCell0.vfy179 z167 z177 z178
theorem z180 : Bad 210 675 (.one 834) := PlusCell0.vfy180 z166 z179
theorem z181 : Bad 206 659 (.one 811) := localOfWall (d := 206) (Sweep.w605 Fast.proved).1 (by decide)
theorem z182 : Bad 205 657 (.one 810) := localOfWall (d := 205) (Sweep.w605 Fast.proved).1 (by decide)
theorem z183 : Bad 204 655 (.one 809) := localOfWall (d := 204) (Sweep.w605 Fast.proved).1 (by decide)
theorem z184 : Bad 203 653 (.one 808) := Fast.z8685
theorem z185 : Bad 202 651 (.one 807) := Fast.z8684
theorem z186 : Bad 206 656 (.node (.node (.node (.node (.one 801) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v87) := PlusCell0.vfy186 z185
theorem z187 : Bad 206 657 (.node (.node (.node (.one 804) (.one 3)) Chunk0.v5) Chunk0.v33) := PlusCell0.vfy187 z184 z186
theorem z188 : Bad 205 655 (.node (.node (.node (.one 804) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy188 z184
theorem z189 : Bad 205 655 (.node (.node (.node (.one 805) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell0.vfy189 z184
theorem z190 : Bad 205 656 (.node (.node (.one 807) (.one 2)) Chunk0.v43) := PlusCell0.vfy190 z183 z188 z189 z184
theorem z191 : Bad 206 658 (.node (.node (.one 807) (.one 3)) Chunk0.v5) := PlusCell0.vfy191 z183 z187 z190
theorem z192 : Bad 206 658 (.node (.node (.one 808) (.one 2)) Chunk0.v43) := PlusCell0.vfy192 z182 z190 z183
theorem z193 : Bad 205 657 (.one 812) := localOfWall (d := 205) (Sweep.w607 Fast.proved).1 (by decide)
theorem z194 : Bad 206 659 (.node (.one 810) (.one 3)) := PlusCell0.vfy194 z182 z191 z192 z193
theorem z195 : Bad 206 660 (.one 813) := PlusCell0.vfy195 z181 z194
theorem z196 : Bad 199 638 (.one 787) := localOfWall (d := 199) (Sweep.w588 Fast.proved).1 (by decide)
theorem z197 : Bad 198 636 (.one 786) := localOfWall (d := 198) (Sweep.w588 Fast.proved).1 (by decide)
theorem z198 : Bad 197 634 (.one 785) := Fast.z8602
theorem z199 : Bad 196 631 (.one 782) := Fast.z8590
theorem z200 : Bad 195 629 (.one 781) := Fast.z8589
theorem z201 : Bad 197 630 Chunk0.v182 := PlusCell0.vfy201
theorem z202 : Bad 198 632 (.node Chunk0.v182 Chunk0.v87) := PlusCell0.vfy202 z201
theorem z203 : Bad 198 633 Chunk0.v186 := PlusCell0.vfy203 z200 z202
theorem z204 : Bad 197 631 (.node (.node (.node (.one 777) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy204 z200
theorem z205 : Bad 197 632 (.node (.node (.one 780) (.one 2)) Chunk0.v43) := PlusCell0.vfy205 z199 z204
theorem z206 : Bad 198 634 Chunk0.v192 := PlusCell0.vfy206 z199 z203 z205
theorem z207 : Bad 199 634 (.node (.node Chunk0.v182 Chunk0.v87) Chunk0.v194) := PlusCell0.vfy207 z202
theorem z208 : Bad 199 635 (.node Chunk0.v186 Chunk0.v87) := PlusCell0.vfy208 z203 z207
theorem z209 : Bad 199 636 (.node Chunk0.v192 Chunk0.v33) := PlusCell0.vfy209 z206 z208
theorem z210 : Bad 199 636 (.node (.node (.node (.one 781) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy210 z198
theorem z211 : Bad 199 636 (.node (.node (.node (.one 782) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell0.vfy211 z198
theorem z212 : Bad 199 637 (.node (.node (.one 783) (.one 3)) Chunk0.v5) := PlusCell0.vfy212 z198 z209 z210 z211
theorem z213 : Bad 199 637 (.node (.node (.one 784) (.one 2)) Chunk0.v43) := PlusCell0.vfy213 z197 z210 z211 z198
theorem z214 : Bad 198 636 (.one 788) := Fast.z6820
theorem z215 : Bad 199 638 (.node (.one 786) (.one 3)) := PlusCell0.vfy215 z197 z212 z213 z214
theorem z216 : Bad 199 639 (.one 789) := PlusCell0.vfy216 z196 z215
theorem z217 : Bad 193 619 (.one 764) := localOfWall (d := 193) (Sweep.w571 Fast.proved).1 (by decide)
theorem z218 : Bad 192 617 (.one 763) := Fast.z10833
theorem z219 : Bad 191 614 (.one 760) := Fast.z8502
theorem z220 : Bad 190 612 (.one 759) := Fast.z8501
theorem z221 : Bad 189 609 (.one 755) := Fast.z8498
theorem z222 : Bad 191 612 Chunk0.v210 := PlusCell0.vfy222 z221
theorem z223 : Bad 192 613 Chunk0.v214 := PlusCell0.vfy223
theorem z224 : Bad 192 614 (.node Chunk0.v210 Chunk0.v33) := PlusCell0.vfy224 z222 z223
theorem z225 : Bad 191 612 (.node (.node (.node (.one 754) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy225
theorem z226 : Bad 191 613 (.node (.node (.one 757) (.one 2)) Chunk0.v43) := PlusCell0.vfy226 z220 z225
theorem z227 : Bad 192 615 Chunk0.v221 := PlusCell0.vfy227 z220 z224 z226
theorem z228 : Bad 192 615 (.node (.node (.one 758) (.one 2)) Chunk0.v43) := PlusCell0.vfy228 z219 z226
theorem z229 : Bad 192 616 (.node (.one 760) (.one 3)) := PlusCell0.vfy229 z219 z227 z228
theorem z230 : Bad 193 615 (.node Chunk0.v214 Chunk0.v194) := PlusCell0.vfy230 z223
theorem z231 : Bad 193 616 (.node (.node Chunk0.v210 Chunk0.v33) Chunk0.v87) := PlusCell0.vfy231 z224 z230
theorem z232 : Bad 193 616 (.node (.node (.node (.node (.one 755) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell0.vfy232 z226 z227
theorem z233 : Bad 192 614 (.node (.node (.node (.one 757) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell0.vfy233 z220
theorem z234 : Bad 193 616 (.node (.node (.node (.node (.one 757) (.one 0)) Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell0.vfy234 z233 z227
theorem z235 : Bad 193 617 (.node Chunk0.v221 Chunk0.v33) := PlusCell0.vfy235 z227 z231 z232 z234
theorem z236 : Bad 193 617 (.node (.node (.node (.one 758) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy236 z229 z232 z228
theorem z237 : Bad 193 617 (.node (.node (.node (.one 760) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell0.vfy237 z229 z234
theorem z238 : Bad 193 618 (.node (.node (.one 760) (.one 3)) Chunk0.v5) := PlusCell0.vfy238 z229 z235 z236 z237
theorem z239 : Bad 193 617 (.node (.node (.node (.one 759) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell0.vfy239 z229
theorem z240 : Bad 191 615 (.one 763) := Fast.z8504
theorem z241 : Bad 193 618 (.node (.node (.one 761) (.one 2)) Chunk0.v43) := PlusCell0.vfy241 z218 z236 z239 z240
theorem z242 : Bad 192 617 (.one 765) := Fast.z6826
theorem z243 : Bad 193 619 (.node (.one 763) (.one 3)) := PlusCell0.vfy243 z218 z238 z241 z242
theorem z244 : Bad 193 620 (.one 766) := PlusCell0.vfy244 z217 z243
theorem z245 : Bad 188 602 (.one 742) := localOfWall (d := 188) (Sweep.w554 Fast.proved).1 (by decide)
theorem z246 : Bad 187 600 (.one 741) := localOfWall (d := 187) (Sweep.w554 Fast.proved).1 (by decide)
theorem z247 : Bad 186 598 (.one 740) := Fast.z8378
theorem z248 : Bad 185 595 (.one 737) := Fast.z8365
theorem z249 : Bad 184 593 (.one 736) := Fast.z8364
theorem z250 : Bad 183 590 (.one 733) := Fast.z8354
theorem z251 : Bad 186 594 Chunk0.v257 := PlusCell0.vfy251 z250
theorem z252 : Bad 187 596 (.node Chunk0.v257 Chunk0.v87) := PlusCell0.vfy252 z251
theorem z253 : Bad 187 597 Chunk0.v261 := PlusCell0.vfy253 z249 z252
theorem z254 : Bad 186 595 (.node (.node (.node (.one 732) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy254 z249
theorem z255 : Bad 186 596 (.node (.node (.one 735) (.one 2)) Chunk0.v43) := PlusCell0.vfy255 z248 z254
theorem z256 : Bad 187 598 Chunk0.v267 := PlusCell0.vfy256 z248 z253 z255
theorem z257 : Bad 188 598 (.node (.node Chunk0.v257 Chunk0.v87) Chunk0.v194) := PlusCell0.vfy257 z252
theorem z258 : Bad 188 599 (.node Chunk0.v261 Chunk0.v87) := PlusCell0.vfy258 z253 z257
theorem z259 : Bad 188 599 (.node (.node (.node (.node (.one 733) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell0.vfy259 z255 z256
theorem z260 : Bad 187 597 (.node (.node (.node (.one 735) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell0.vfy260 z248
theorem z261 : Bad 188 599 (.node (.node (.node (.node (.one 735) (.one 0)) Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell0.vfy261 z260 z256
theorem z262 : Bad 188 600 (.node Chunk0.v267 Chunk0.v33) := PlusCell0.vfy262 z256 z258 z259 z261
theorem z263 : Bad 188 600 (.node (.node (.node (.one 736) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy263 z247 z259
theorem z264 : Bad 188 600 (.node (.node (.node (.one 737) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell0.vfy264 z247
theorem z265 : Bad 188 601 (.node (.node (.one 738) (.one 3)) Chunk0.v5) := PlusCell0.vfy265 z247 z262 z263 z264
theorem z266 : Bad 188 600 (.node (.node (.node (.one 738) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell0.vfy266 z247
theorem z267 : Bad 188 601 (.node (.node (.one 739) (.one 2)) Chunk0.v43) := PlusCell0.vfy267 z246 z263 z264 z266 z247
theorem z268 : Bad 187 600 (.one 743) := Fast.z6831
theorem z269 : Bad 188 602 (.node (.one 741) (.one 3)) := PlusCell0.vfy269 z246 z265 z267 z268
theorem z270 : Bad 188 603 (.one 744) := PlusCell0.vfy270 z245 z269
theorem z271 : Bad 183 585 (.one 720) := localOfWall (d := 183) (Sweep.w537 Fast.proved).1 (by decide)
theorem z272 : Bad 182 583 (.one 719) := localOfWall (d := 182) (Sweep.w537 Fast.proved).1 (by decide)
theorem z273 : Bad 181 581 (.one 718) := localOfWall (d := 181) (Sweep.w537 Fast.proved).1 (by decide)
theorem z274 : Bad 180 579 (.one 717) := Fast.z8170
theorem z275 : Bad 179 575 (.one 711) := Fast.z8117
theorem z276 : Bad 178 573 (.one 711) := Fast.z8122
theorem z277 : Bad 180 576 (.node (.node (.one 708) (.one 4)) Chunk0.v5) := PlusCell0.vfy277 z276
theorem z278 : Bad 180 576 (.node (.node (.one 709) (.one 3)) Chunk0.v43) := PlusCell0.vfy278 z275
theorem z279 : Bad 180 577 (.node (.one 712) (.one 3)) := PlusCell0.vfy279 z275 z277 z278
theorem z280 : Bad 181 577 Chunk0.v302 := PlusCell0.vfy280 z276
theorem z281 : Bad 182 579 (.node Chunk0.v302 Chunk0.v87) := PlusCell0.vfy281 z280
theorem z282 : Bad 182 580 Chunk0.v306 := PlusCell0.vfy282 z279 z281
theorem z283 : Bad 183 581 (.node (.node Chunk0.v302 Chunk0.v87) Chunk0.v194) := PlusCell0.vfy283 z281
theorem z284 : Bad 183 582 (.node Chunk0.v306 Chunk0.v87) := PlusCell0.vfy284 z282 z283
theorem z285 : Bad 183 582 (.node (.node (.node (.node (.one 711) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell0.vfy285 z274
theorem z286 : Bad 183 583 (.node (.node (.node (.one 713) (.one 3)) Chunk0.v5) Chunk0.v33) := PlusCell0.vfy286 z274 z284 z285
theorem z287 : Bad 183 583 (.node (.node (.node (.one 714) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell0.vfy287 z273 z285
theorem z288 : Bad 183 583 (.node (.node (.node (.one 715) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell0.vfy288 z273
theorem z289 : Bad 183 584 (.node (.node (.one 716) (.one 3)) Chunk0.v5) := PlusCell1.vfy289 z273 z286 z287 z288
theorem z290 : Bad 183 583 (.node (.node (.node (.one 716) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy290 z273
theorem z291 : Bad 183 584 (.node (.node (.one 717) (.one 2)) Chunk0.v43) := PlusCell1.vfy291 z272 z287 z288 z290 z273
theorem z292 : Bad 182 583 (.one 721) := Fast.z6836
theorem z293 : Bad 183 585 (.node (.one 719) (.one 3)) := PlusCell1.vfy293 z272 z289 z291 z292
theorem z294 : Bad 183 586 (.one 722) := PlusCell1.vfy294 z271 z293
theorem z295 : Bad 178 568 (.one 698) := localOfWall (d := 178) (Sweep.w520 Fast.proved).1 (by decide)
theorem z296 : Bad 177 566 (.one 697) := localOfWall (d := 177) (Sweep.w520 Fast.proved).1 (by decide)
theorem z297 : Bad 176 564 (.one 696) := Fast.z7946
theorem z298 : Bad 175 562 (.one 695) := Fast.z7945
theorem z299 : Bad 174 560 (.one 694) := Fast.z7944
theorem z300 : Bad 173 556 (.one 688) := Fast.z7873
theorem z301 : Bad 172 554 (.one 688) := Fast.z7890
theorem z302 : Bad 174 557 (.node (.node (.one 685) (.one 4)) Chunk0.v5) := PlusCell1.vfy302 z301
theorem z303 : Bad 174 557 (.node (.node (.one 686) (.one 3)) Chunk0.v43) := PlusCell1.vfy303 z300
theorem z304 : Bad 174 558 (.node (.one 689) (.one 3)) := PlusCell1.vfy304 z300 z302 z303
theorem z305 : Bad 177 562 Chunk0.v338 := PlusCell1.vfy305 z304
theorem z306 : Bad 178 564 (.node Chunk0.v338 Chunk0.v194) := PlusCell1.vfy306 z305
theorem z307 : Bad 178 565 (.node (.node Chunk0.v341 Chunk0.v33) Chunk0.v87) := PlusCell1.vfy307 z299 z306
theorem z308 : Bad 177 563 (.node (.node Chunk0.v341 Chunk0.v229) Chunk0.v232) := PlusCell1.vfy308 z299
theorem z309 : Bad 177 564 (.node (.node (.node (.one 691) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell1.vfy309 z298 z308
theorem z310 : Bad 178 566 (.node (.node (.node (.one 691) (.one 3)) Chunk0.v5) Chunk0.v33) := PlusCell1.vfy310 z298 z307 z309
theorem z311 : Bad 177 564 (.node (.node (.node (.one 692) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy311 z298
theorem z312 : Bad 177 564 (.node (.node (.node (.one 693) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy312 z298
theorem z313 : Bad 177 565 (.node (.node (.one 694) (.one 2)) Chunk0.v43) := PlusCell1.vfy313 z297 z309 z311 z312 z298
theorem z314 : Bad 176 564 (.one 698) := localOfWall (d := 176) (Sweep.w522 Fast.proved).1 (by decide)
theorem z315 : Bad 178 567 (.node (.node (.one 694) (.one 3)) Chunk0.v5) := PlusCell1.vfy315 z297 z310 z313 z314
theorem z316 : Bad 178 566 (.node (.node (.node (.one 694) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy316 z297
theorem z317 : Bad 178 567 (.node (.node (.one 695) (.one 2)) Chunk0.v43) := PlusCell1.vfy317 z296 z313 z314 z316 z297
theorem z318 : Bad 177 566 (.one 699) := localOfWall (d := 177) (Sweep.w522 Fast.proved).1 (by decide)
theorem z319 : Bad 178 568 (.node (.one 697) (.one 3)) := PlusCell1.vfy319 z296 z315 z317 z318
theorem z320 : Bad 178 569 (.one 700) := PlusCell1.vfy320 z295 z319
theorem z321 : Bad 173 551 (.one 676) := localOfWall (d := 173) (Sweep.w503 Fast.proved).1 (by decide)
theorem z322 : Bad 172 549 (.one 675) := localOfWall (d := 172) (Sweep.w503 Fast.proved).1 (by decide)
theorem z323 : Bad 171 547 (.one 674) := localOfWall (d := 171) (Sweep.w503 Fast.proved).1 (by decide)
theorem z324 : Bad 170 545 (.one 673) := localOfWall (d := 170) (Sweep.w503 Fast.proved).1 (by decide)
theorem z325 : Bad 169 543 (.one 672) := Fast.z7758
theorem z326 : Bad 168 541 (.one 671) := Fast.z7757
theorem z327 : Bad 173 547 (.node (.node (.node (.node (.node (.one 663) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v87) Chunk0.v194) := PlusCell1.vfy327 z326
theorem z328 : Bad 173 548 (.node (.node Chunk0.v373 Chunk0.v33) Chunk0.v87) := PlusCell1.vfy328 z325 z327
theorem z329 : Bad 172 546 (.node (.node Chunk0.v373 Chunk0.v229) Chunk0.v232) := PlusCell1.vfy329 z325
theorem z330 : Bad 172 547 (.node (.node (.node (.one 669) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell1.vfy330 z324 z329 z325
theorem z331 : Bad 173 549 (.node (.node (.node (.one 669) (.one 3)) Chunk0.v5) Chunk0.v33) := PlusCell1.vfy331 z324 z328 z330
theorem z332 : Bad 172 547 (.node (.node (.node (.one 670) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy332 z324
theorem z333 : Bad 170 545 (.one 675) := Fast.z6923
theorem z334 : Bad 172 547 (.node (.node (.node (.one 671) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy334 z324
theorem z335 : Bad 172 548 (.node (.node (.one 672) (.one 2)) Chunk0.v43) := PlusCell1.vfy335 z323 z330 z332 z333 z334 z324
theorem z336 : Bad 171 547 (.one 676) := localOfWall (d := 171) (Sweep.w505 Fast.proved).1 (by decide)
theorem z337 : Bad 173 550 (.node (.node (.one 672) (.one 3)) Chunk0.v5) := PlusCell1.vfy337 z323 z331 z335 z336
theorem z338 : Bad 173 549 (.node (.node (.node (.one 672) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy338 z323
theorem z339 : Bad 173 550 (.node (.node (.one 673) (.one 2)) Chunk0.v43) := PlusCell1.vfy339 z322 z335 z336 z338 z323
theorem z340 : Bad 172 549 (.one 677) := localOfWall (d := 172) (Sweep.w505 Fast.proved).1 (by decide)
theorem z341 : Bad 173 551 (.node (.one 675) (.one 3)) := PlusCell1.vfy341 z322 z337 z339 z340
theorem z342 : Bad 173 552 (.one 678) := PlusCell1.vfy342 z321 z341
theorem z343 : Bad 166 530 (.one 652) := localOfWall (d := 166) (Sweep.w486 Fast.proved).1 (by decide)
theorem z344 : Bad 165 528 (.one 651) := localOfWall (d := 165) (Sweep.w486 Fast.proved).1 (by decide)
theorem z345 : Bad 164 526 (.one 650) := Fast.z7473
theorem z346 : Bad 163 523 (.one 647) := Fast.z7379
theorem z347 : Bad 162 520 (.one 644) := Fast.z7367
theorem z348 : Bad 161 518 (.one 643) := Fast.z7366
theorem z349 : Bad 164 521 Chunk0.v402 := PlusCell1.vfy349
theorem z350 : Bad 164 522 Chunk0.v405 := PlusCell1.vfy350 z348 z349
theorem z351 : Bad 163 520 (.node (.node (.node (.one 639) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell1.vfy351 z348
theorem z352 : Bad 163 521 (.node (.node (.one 642) (.one 2)) Chunk0.v43) := PlusCell1.vfy352 z347 z351
theorem z353 : Bad 164 523 Chunk0.v411 := PlusCell1.vfy353 z347 z350 z352
theorem z354 : Bad 165 523 (.node Chunk0.v402 Chunk0.v194) := PlusCell1.vfy354 z349
theorem z355 : Bad 165 524 (.node Chunk0.v405 Chunk0.v87) := PlusCell1.vfy355 z350 z354
theorem z356 : Bad 165 524 (.node (.node (.node (.node (.one 640) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell1.vfy356 z352 z353
theorem z357 : Bad 164 522 (.node (.node (.node (.one 642) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell1.vfy357 z347
theorem z358 : Bad 165 524 (.node (.node (.node (.node (.one 642) (.one 0)) Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell1.vfy358 z357 z353
theorem z359 : Bad 165 525 (.node Chunk0.v411 Chunk0.v33) := PlusCell1.vfy359 z353 z355 z356 z358
theorem z360 : Bad 165 525 (.node Chunk0.v426 Chunk0.v94) := PlusCell1.vfy360 z346 z356
theorem z361 : Bad 165 525 (.node (.node (.node (.one 644) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy361 z346
theorem z362 : Bad 165 526 Chunk0.v432 := PlusCell1.vfy362 z346 z359 z360 z361
theorem z363 : Bad 166 526 (.node (.node Chunk0.v405 Chunk0.v87) Chunk0.v194) := PlusCell1.vfy363 z355
theorem z364 : Bad 166 527 (.node (.node Chunk0.v411 Chunk0.v33) Chunk0.v87) := PlusCell1.vfy364 z359 z363
theorem z365 : Bad 166 527 (.node (.node (.node (.node (.one 643) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell1.vfy365 z362 z360
theorem z366 : Bad 165 525 (.node (.node Chunk0.v438 Chunk0.v43) Chunk0.v98) := PlusCell1.vfy366 z346 z358
theorem z367 : Bad 166 527 (.node (.node (.node Chunk0.v438 Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell1.vfy367 z362 z366
theorem z368 : Bad 166 528 (.node Chunk0.v432 Chunk0.v33) := PlusCell1.vfy368 z362 z364 z365 z367
theorem z369 : Bad 164 523 (.node (.node (.node (.one 643) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy369 z357
theorem z370 : Bad 165 525 (.node (.node Chunk0.v426 Chunk0.v229) Chunk0.v450) := PlusCell1.vfy370 z369 z358
theorem z371 : Bad 162 522 (.one 649) := Fast.z7479
theorem z372 : Bad 165 524 (.node (.node (.node (.node (.node (.one 644) (.one 1)) Chunk0.v93) Chunk0.v171) (.node Chunk0.v449 Chunk0.v86)) Chunk0.v459) := PlusCell1.vfy372 z371
theorem z373 : Bad 163 524 (.one 650) := Fast.z7480
theorem z374 : Bad 165 524 (.node (.node (.node (.node (.one 644) (.one 0)) Chunk0.v43) Chunk0.v457) Chunk0.v464) := PlusCell1.vfy374 z346
theorem z375 : Bad 165 524 (.node (.node (.node (.node (.one 644) (.one 0)) Chunk0.v91) Chunk0.v171) Chunk0.v458) := PlusCell1.vfy375 z346
theorem z376 : Bad 165 525 (.node (.node (.node (.node (.one 645) (.one 2)) Chunk0.v93) Chunk0.v171) (.node Chunk0.v449 Chunk0.v86)) := PlusCell1.vfy376 z372 z373 z374 z375
theorem z377 : Bad 165 524 (.node (.node (.node Chunk0.v438 Chunk0.v473) Chunk0.v171) Chunk0.v458) := PlusCell1.vfy377 z346
theorem z378 : Bad 165 524 (.node (.node (.node Chunk0.v438 Chunk0.v473) Chunk0.v477) Chunk0.v239) := PlusCell1.vfy378 z346
theorem z379 : Bad 165 525 (.node (.node (.node (.node (.one 646) (.one 0)) Chunk0.v473) Chunk0.v98) Chunk0.v483) := PlusCell1.vfy379 z377 z378
theorem z380 : Bad 165 526 (.node (.node (.node (.one 646) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy380 z361 z370 z376 z366 z379 z373
theorem z381 : Bad 166 528 (.node (.node (.node (.one 646) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell1.vfy381 z345 z365 z380 z373
theorem z382 : Bad 164 526 (.one 652) := localOfWall (d := 164) (Sweep.w488 Fast.proved).1 (by decide)
theorem z383 : Bad 166 528 (.node (.node (.node (.one 647) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy383 z345 z380
theorem z384 : Bad 166 529 (.node (.node (.one 648) (.one 3)) Chunk0.v5) := PlusCell1.vfy384 z345 z368 z381 z382 z383
theorem z385 : Bad 166 528 (.node (.node (.node (.one 648) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy385 z345
theorem z386 : Bad 166 529 (.node (.node (.one 649) (.one 2)) Chunk0.v43) := PlusCell1.vfy386 z344 z381 z383 z382 z385 z345
theorem z387 : Bad 165 528 (.one 653) := localOfWall (d := 165) (Sweep.w488 Fast.proved).1 (by decide)
theorem z388 : Bad 166 530 (.node (.one 651) (.one 3)) := PlusCell1.vfy388 z344 z384 z386 z387
theorem z389 : Bad 166 531 (.one 654) := PlusCell1.vfy389 z343 z388
theorem z390 : Bad 319 1037 (.one 1293) := pathBad 0 [1291] (by decide +kernel)
theorem z391 : Bad 318 1035 (.one 1292) := pathBad 0 [1290] (by decide +kernel)
theorem z392 : Bad 319 1037 (.node (.one 1292) (.one 3)) := PlusCell1.vfy392 z391
theorem z393 : Bad 319 1038 (.one 1295) := PlusCell1.vfy393 z390 z392
theorem z394 : Bad 313 1018 (.one 1270) := pathBad 0 [1268] (by decide +kernel)
theorem z395 : Bad 312 1016 (.one 1269) := pathBad 0 [1267] (by decide +kernel)
theorem z396 : Bad 313 1018 (.node (.one 1269) (.one 3)) := PlusCell1.vfy396 z395
theorem z397 : Bad 313 1019 (.one 1272) := PlusCell1.vfy397 z394 z396
theorem z398 : Bad 161 513 (.one 630) := localOfWall (d := 161) (Sweep.w469 Fast.proved).1 (by decide)
theorem z399 : Bad 160 511 (.one 629) := localOfWall (d := 160) (Sweep.w469 Fast.proved).1 (by decide)
theorem z400 : Bad 159 509 (.one 628) := Fast.z14684
theorem z401 : Bad 158 506 (.one 625) := Fast.z10003
theorem z402 : Bad 157 504 (.one 624) := Fast.z7304
theorem z403 : Bad 156 502 (.one 623) := Fast.z7188
theorem z404 : Bad 155 498 (.one 617) := Fast.z7123
theorem z405 : Bad 157 501 (.node (.node (.one 616) (.one 3)) Chunk0.v5) := PlusCell1.vfy405 z404
theorem z406 : Bad 159 504 Chunk0.v509 := PlusCell1.vfy406 z405
theorem z407 : Bad 160 506 (.node Chunk0.v509 Chunk0.v194) := PlusCell1.vfy407 z406
theorem z408 : Bad 160 507 (.node (.node Chunk0.v512 Chunk0.v33) Chunk0.v87) := PlusCell1.vfy408 z403 z407
theorem z409 : Bad 159 505 (.node (.node Chunk0.v512 Chunk0.v229) Chunk0.v232) := PlusCell1.vfy409 z403
theorem z410 : Bad 159 506 (.node Chunk0.v518 Chunk0.v94) := PlusCell1.vfy410 z402 z409
theorem z411 : Bad 160 508 Chunk0.v521 := PlusCell1.vfy411 z402 z408 z410
theorem z412 : Bad 159 506 (.node (.node (.node (.one 621) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy412 z402
theorem z413 : Bad 159 506 (.node (.node (.node (.one 622) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy413 z402
theorem z414 : Bad 159 507 (.node (.node (.one 623) (.one 2)) Chunk0.v43) := PlusCell1.vfy414 z401 z410 z412 z413 z402
theorem z415 : Bad 160 509 Chunk0.v531 := PlusCell1.vfy415 z401 z411 z414
theorem z416 : Bad 161 508 (.node (.node Chunk0.v509 Chunk0.v194) Chunk0.v533) := PlusCell1.vfy416 z407
theorem z417 : Bad 161 509 (.node (.node (.node Chunk0.v512 Chunk0.v33) Chunk0.v87) Chunk0.v194) := PlusCell1.vfy417 z408 z416
theorem z418 : Bad 161 509 (.node (.node (.node (.node (.node (.one 618) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v539) Chunk0.v542) := PlusCell1.vfy418 z410 z411
theorem z419 : Bad 160 507 (.node (.node Chunk0.v545 Chunk0.v98) Chunk0.v239) := PlusCell1.vfy419 z402
theorem z420 : Bad 161 509 (.node (.node (.node Chunk0.v545 Chunk0.v33) Chunk0.v239) Chunk0.v550) := PlusCell1.vfy420 z419 z411
theorem z421 : Bad 161 510 (.node Chunk0.v521 Chunk0.v87) := PlusCell1.vfy421 z411 z417 z418 z420
theorem z422 : Bad 161 510 (.node (.node (.node (.node (.one 621) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell1.vfy422 z415 z418 z414
theorem z423 : Bad 160 508 (.node (.node Chunk0.v557 Chunk0.v43) Chunk0.v98) := PlusCell1.vfy423 z401 z419
theorem z424 : Bad 161 510 (.node (.node (.node Chunk0.v557 Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell1.vfy424 z415 z420 z423
theorem z425 : Bad 161 511 (.node Chunk0.v531 Chunk0.v33) := PlusCell1.vfy425 z415 z421 z422 z424
theorem z426 : Bad 160 507 (.node (.node Chunk0.v518 Chunk0.v449) Chunk0.v464) := PlusCell1.vfy426 z402
theorem z427 : Bad 160 508 (.node (.node (.node (.node (.one 621) (.one 3)) Chunk0.v91) Chunk0.v229) Chunk0.v450) := PlusCell1.vfy427 z412 z426 z419
theorem z428 : Bad 160 507 (.node (.node (.node (.node (.one 621) (.one 0)) Chunk0.v43) Chunk0.v98) Chunk0.v458) := PlusCell1.vfy428 z402
theorem z429 : Bad 160 508 (.node (.node (.node (.one 623) (.one 2)) Chunk0.v8) Chunk0.v449) := PlusCell1.vfy429 z401 z426 z428
theorem z430 : Bad 160 507 (.node (.node (.node Chunk0.v557 Chunk0.v473) Chunk0.v171) Chunk0.v458) := PlusCell1.vfy430 z402 z401
theorem z431 : Bad 160 508 (.node (.node (.node (.node (.one 624) (.one 0)) Chunk0.v473) Chunk0.v98) Chunk0.v483) := PlusCell1.vfy431 z430 z414
theorem z432 : Bad 158 507 (.one 628) := Fast.z7215
theorem z433 : Bad 160 509 (.node (.node (.node (.one 624) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy433 z414 z427 z429 z423 z431 z432
theorem z434 : Bad 161 511 (.node (.node (.node (.one 624) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell1.vfy434 z400 z422 z433 z432
theorem z435 : Bad 159 509 (.one 630) := Fast.z7027
theorem z436 : Bad 161 511 (.node (.node (.node (.one 625) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell1.vfy436 z400 z433
theorem z437 : Bad 161 512 (.node (.node (.one 626) (.one 3)) Chunk0.v5) := PlusCell1.vfy437 z400 z425 z434 z435 z436
theorem z438 : Bad 161 511 (.node (.node (.node (.one 626) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell1.vfy438 z400
theorem z439 : Bad 161 512 (.node (.node (.one 627) (.one 2)) Chunk0.v43) := PlusCell2.vfy439 z399 z434 z436 z435 z438 z400
theorem z440 : Bad 160 511 (.one 631) := localOfWall (d := 160) (Sweep.w471 Fast.proved).1 (by decide)
theorem z441 : Bad 161 513 (.node (.one 629) (.one 3)) := PlusCell2.vfy441 z399 z437 z439 z440
theorem z442 : Bad 161 514 (.one 632) := PlusCell2.vfy442 z398 z441
theorem z443 : Bad 308 1001 (.one 1248) := pathBad 0 [1246] (by decide +kernel)
theorem z444 : Bad 308 1001 (.node (.one 1247) (.one 3)) := PlusCell2.vfy444
theorem z445 : Bad 308 1002 (.one 1250) := PlusCell2.vfy445 z443 z444
theorem z446 : Bad 302 981 (.one 1223) := pathBad 0 [1221] (by decide +kernel)
theorem z447 : Bad 301 979 (.one 1222) := pathBad 0 [1220] (by decide +kernel)
theorem z448 : Bad 302 981 (.node (.one 1222) (.one 3)) := PlusCell2.vfy448 z447
theorem z449 : Bad 302 982 (.one 1225) := PlusCell2.vfy449 z446 z448
theorem z450 : Bad 302 981 (.node (.node (.one 1221) (.one 3)) Chunk0.v5) := PlusCell2.vfy450
theorem z451 : Bad 302 981 (.node (.node (.one 1223) (.one 2)) Chunk0.v8) := PlusCell2.vfy451
theorem z452 : Bad 302 982 (.node (.one 1224) (.one 3)) := PlusCell2.vfy452 z448 z450 z451
theorem z453 : Bad 302 983 (.one 1227) := PlusCell2.vfy453 z449 z452
theorem z454 : Bad 155 494 (.one 607) := localOfWall (d := 155) (Sweep.w452 Fast.proved).1 (by decide)
theorem z455 : Bad 154 492 (.one 606) := localOfWall (d := 154) (Sweep.w452 Fast.proved).1 (by decide)
theorem z456 : Bad 153 490 (.one 605) := Fast.z10727
theorem z457 : Bad 152 487 (.one 602) := Fast.z10585
theorem z458 : Bad 151 485 (.one 601) := Fast.z10584
theorem z459 : Bad 150 482 (.one 598) := Fast.z10564
theorem z460 : Bad 149 480 (.one 597) := Fast.z10563
theorem z461 : Bad 153 485 Chunk0.v609 := PlusCell2.vfy461 z460
theorem z462 : Bad 153 486 (.node Chunk0.v611 Chunk0.v33) := PlusCell2.vfy462 z459 z461
theorem z463 : Bad 154 487 (.node Chunk0.v609 Chunk0.v194) := PlusCell2.vfy463 z461
theorem z464 : Bad 154 488 (.node (.node Chunk0.v611 Chunk0.v33) Chunk0.v87) := PlusCell2.vfy464 z462 z463
theorem z465 : Bad 153 486 (.node (.node Chunk0.v611 Chunk0.v229) Chunk0.v232) := PlusCell2.vfy465
theorem z466 : Bad 153 487 (.node Chunk0.v618 Chunk0.v94) := PlusCell2.vfy466 z458 z465
theorem z467 : Bad 154 489 Chunk0.v621 := PlusCell2.vfy467 z458 z464 z466
theorem z468 : Bad 153 487 (.node (.node (.node (.one 598) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell2.vfy468 z458
theorem z469 : Bad 153 487 (.node (.node (.node (.one 599) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy469 z458
theorem z470 : Bad 153 488 (.node (.node (.one 600) (.one 2)) Chunk0.v43) := PlusCell2.vfy470 z457 z466 z468 z469 z458
theorem z471 : Bad 154 490 Chunk0.v631 := PlusCell2.vfy471 z457 z467 z470
theorem z472 : Bad 155 489 (.node (.node Chunk0.v609 Chunk0.v194) Chunk0.v533) := PlusCell2.vfy472 z463
theorem z473 : Bad 155 490 (.node (.node (.node Chunk0.v611 Chunk0.v33) Chunk0.v87) Chunk0.v194) := PlusCell2.vfy473 z464 z472
theorem z474 : Bad 155 490 (.node (.node (.node (.node (.node (.one 595) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v539) Chunk0.v542) := PlusCell2.vfy474 z466 z467
theorem z475 : Bad 154 488 (.node (.node Chunk0.v640 Chunk0.v98) Chunk0.v239) := PlusCell2.vfy475 z458
theorem z476 : Bad 155 490 (.node (.node (.node Chunk0.v640 Chunk0.v33) Chunk0.v239) Chunk0.v550) := PlusCell2.vfy476 z475 z467
theorem z477 : Bad 155 491 (.node Chunk0.v621 Chunk0.v87) := PlusCell2.vfy477 z467 z473 z474 z476
theorem z478 : Bad 155 491 (.node (.node (.node (.node (.one 598) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell2.vfy478 z471 z474 z470
theorem z479 : Bad 154 489 (.node (.node (.node (.one 600) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell2.vfy479 z457 z475
theorem z480 : Bad 155 491 (.node (.node (.node (.node (.one 600) (.one 0)) Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell2.vfy480 z471 z476 z479
theorem z481 : Bad 155 492 (.node Chunk0.v631 Chunk0.v33) := PlusCell2.vfy481 z471 z477 z478 z480
theorem z482 : Bad 155 491 (.node (.node (.node (.node (.one 599) (.one 2)) Chunk0.v91) Chunk0.v94) Chunk0.v239) := PlusCell2.vfy482 z456
theorem z483 : Bad 154 488 (.node (.node Chunk0.v618 Chunk0.v449) Chunk0.v464) := PlusCell2.vfy483 z458
theorem z484 : Bad 154 489 (.node (.node (.node (.node (.one 598) (.one 3)) Chunk0.v91) Chunk0.v229) Chunk0.v450) := PlusCell2.vfy484 z468 z483 z475
theorem z485 : Bad 154 488 (.node (.node (.node (.node (.one 598) (.one 0)) Chunk0.v43) Chunk0.v98) Chunk0.v458) := PlusCell2.vfy485 z458
theorem z486 : Bad 154 489 (.node (.node (.node (.one 600) (.one 2)) Chunk0.v8) Chunk0.v449) := PlusCell2.vfy486 z457 z483 z470 z485
theorem z487 : Bad 154 489 (.node (.node (.node (.node (.one 601) (.one 0)) Chunk0.v473) Chunk0.v98) Chunk0.v483) := PlusCell2.vfy487 z470
theorem z488 : Bad 152 488 (.one 605) := Fast.z10731
theorem z489 : Bad 154 490 (.node (.node (.node (.one 601) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell2.vfy489 z470 z484 z486 z479 z487 z488
theorem z490 : Bad 154 489 (.node (.node (.node (.one 600) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy490 z457
theorem z491 : Bad 154 488 (.node (.node (.node (.node (.one 598) (.one 0)) Chunk0.v5) Chunk0.v457) Chunk0.v685) := PlusCell2.vfy491 z458
theorem z492 : Bad 154 489 (.node (.node (.node (.node (.one 599) (.one 3)) Chunk0.v93) Chunk0.v449) Chunk0.v450) := PlusCell2.vfy492 z469 z491
theorem z493 : Bad 154 489 (.node (.node (.node (.one 601) (.one 0)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy493 z457 z491
theorem z494 : Bad 154 490 (.node (.node (.node (.one 602) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy494 z490 z492 z493 z488
theorem z495 : Bad 155 492 (.node (.node (.node (.one 601) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell2.vfy495 z456 z478 z482 z489 z494 z488
theorem z496 : Bad 153 490 (.one 607) := Fast.z14599
theorem z497 : Bad 155 492 (.node (.node (.node (.one 602) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell2.vfy497 z456 z489
theorem z498 : Bad 155 493 (.node (.node (.one 603) (.one 3)) Chunk0.v5) := PlusCell2.vfy498 z456 z481 z495 z496 z497
theorem z499 : Bad 155 492 (.node (.node (.node (.one 603) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy499 z456 z494
theorem z500 : Bad 154 492 (.one 608) := Fast.z14600
theorem z501 : Bad 155 493 (.node (.node (.one 604) (.one 2)) Chunk0.v43) := PlusCell2.vfy501 z455 z495 z497 z496 z499 z456 z500
theorem z502 : Bad 155 494 (.node (.one 606) (.one 3)) := PlusCell2.vfy502 z455 z498 z501 z500
theorem z503 : Bad 155 495 (.one 609) := PlusCell2.vfy503 z454 z502
theorem z504 : Bad 299 969 (.one 1205) := localOfWall (d := 299) (Sweep.w906 Fast.proved).1 (by decide)
theorem z505 : Bad 298 967 (.one 1204) := localOfWall (d := 298) (Sweep.w906 Fast.proved).1 (by decide)
theorem z506 : Bad 297 965 (.one 1203) := Fast.z9739
theorem z507 : Bad 299 968 (.node (.node (.one 1201) (.one 3)) Chunk0.v5) := PlusCell2.vfy507 z506
theorem z508 : Bad 299 969 (.node (.one 1204) (.one 3)) := PlusCell2.vfy508 z505 z507
theorem z509 : Bad 299 970 (.one 1207) := PlusCell2.vfy509 z504 z508
theorem z510 : Bad 297 958 (.one 1186) := localOfWall (d := 297) (Sweep.w889 Fast.proved).1 (by decide)
theorem z511 : Bad 296 956 (.one 1185) := localOfWall (d := 296) (Sweep.w889 Fast.proved).1 (by decide)
theorem z512 : Bad 295 954 (.one 1184) := localOfWall (d := 295) (Sweep.w889 Fast.proved).1 (by decide)
theorem z513 : Bad 297 957 (.node (.node (.one 1182) (.one 3)) Chunk0.v5) := PlusCell2.vfy513 z512
theorem z514 : Bad 297 958 (.node (.one 1185) (.one 3)) := PlusCell2.vfy514 z511 z513
theorem z515 : Bad 297 959 (.one 1188) := PlusCell2.vfy515 z510 z514
theorem z516 : Bad 151 479 (.one 586) := localOfWall (d := 151) (Sweep.w435 Fast.proved).1 (by decide)
theorem z517 : Bad 150 477 (.one 585) := Fast.z20499
theorem z518 : Bad 149 474 (.one 582) := Fast.z20405
theorem z519 : Bad 148 472 (.one 581) := Fast.z20404
theorem z520 : Bad 147 470 (.one 580) := Fast.z20403
theorem z521 : Bad 146 468 (.one 579) := Fast.z14586
theorem z522 : Bad 150 472 Chunk0.v720 := PlusCell2.vfy522
theorem z523 : Bad 150 473 (.node (.node Chunk0.v722 Chunk0.v33) Chunk0.v87) := PlusCell2.vfy523 z521 z522
theorem z524 : Bad 149 471 (.node (.node Chunk0.v722 Chunk0.v229) Chunk0.v232) := PlusCell2.vfy524 z521
theorem z525 : Bad 149 472 (.node (.node (.node (.one 576) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell2.vfy525 z520 z524
theorem z526 : Bad 150 474 Chunk0.v731 := PlusCell2.vfy526 z520 z523 z525
theorem z527 : Bad 149 472 (.node (.node (.node (.one 577) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell2.vfy527 z520
theorem z528 : Bad 149 472 (.node (.node (.node (.one 578) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy528 z520
theorem z529 : Bad 149 473 (.node (.node (.one 579) (.one 2)) Chunk0.v43) := PlusCell2.vfy529 z519 z525 z527 z528 z520
theorem z530 : Bad 148 472 (.one 583) := Fast.z20480
theorem z531 : Bad 150 475 Chunk0.v741 := PlusCell2.vfy531 z519 z526 z529 z530
theorem z532 : Bad 150 474 (.node (.node (.node (.one 579) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy532 z519
theorem z533 : Bad 150 475 (.node (.node (.one 580) (.one 2)) Chunk0.v43) := PlusCell2.vfy533 z518 z529 z530 z532 z519
theorem z534 : Bad 149 474 (.one 584) := Fast.z20497
theorem z535 : Bad 150 476 (.node (.one 582) (.one 3)) := PlusCell2.vfy535 z518 z531 z533 z534
theorem z536 : Bad 151 474 (.node Chunk0.v720 Chunk0.v533) := PlusCell2.vfy536 z522
theorem z537 : Bad 151 475 (.node (.node (.node Chunk0.v722 Chunk0.v33) Chunk0.v87) Chunk0.v194) := PlusCell2.vfy537 z523 z536
theorem z538 : Bad 151 475 (.node (.node (.node (.node (.node (.one 574) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v539) Chunk0.v542) := PlusCell2.vfy538 z525 z526
theorem z539 : Bad 150 473 (.node (.node Chunk0.v756 Chunk0.v98) Chunk0.v239) := PlusCell2.vfy539 z520
theorem z540 : Bad 151 475 (.node (.node (.node Chunk0.v756 Chunk0.v33) Chunk0.v239) Chunk0.v550) := PlusCell2.vfy540 z539 z526
theorem z541 : Bad 151 476 (.node Chunk0.v731 Chunk0.v87) := PlusCell2.vfy541 z526 z537 z538 z540
theorem z542 : Bad 151 476 (.node (.node (.node (.node (.one 577) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell2.vfy542 z531 z538 z529
theorem z543 : Bad 150 474 (.node (.node Chunk0.v767 Chunk0.v43) Chunk0.v98) := PlusCell2.vfy543 z519 z539
theorem z544 : Bad 150 473 (.node (.node (.node Chunk0.v767 Chunk0.v32) Chunk0.v171) Chunk0.v483) := PlusCell2.vfy544 z519
theorem z545 : Bad 151 475 (.node (.node (.node (.node Chunk0.v767 Chunk0.v32) Chunk0.v33) Chunk0.v483) Chunk0.v775) := PlusCell2.vfy545 z544
theorem z546 : Bad 151 476 (.node (.node (.node Chunk0.v767 Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell2.vfy546 z531 z540 z543 z545
theorem z547 : Bad 151 476 (.node (.node (.node Chunk0.v767 Chunk0.v43) Chunk0.v98) Chunk0.v239) := PlusCell2.vfy547 z531
theorem z548 : Bad 151 477 (.node Chunk0.v741 Chunk0.v33) := PlusCell2.vfy548 z531 z541 z542 z546 z547
theorem z549 : Bad 151 476 (.node (.node (.node (.node (.one 578) (.one 2)) Chunk0.v91) Chunk0.v94) Chunk0.v239) := PlusCell2.vfy549 z533
theorem z550 : Bad 151 476 (.node (.node (.node (.node (.one 578) (.one 3)) Chunk0.v91) Chunk0.v229) Chunk0.v450) := PlusCell2.vfy550 z529 z531
theorem z551 : Bad 151 474 (.node (.node (.node Chunk0.v756 Chunk0.v98) Chunk0.v458) Chunk0.v791) := PlusCell2.vfy551 z519 z520
theorem z552 : Bad 151 474 (.node (.node (.node (.node (.node (.one 577) (.one 0)) Chunk0.v473) Chunk0.v94) Chunk0.v239) Chunk0.v459) := PlusCell2.vfy552 z520
theorem z553 : Bad 151 475 (.node (.node (.node Chunk0.v767 Chunk0.v43) Chunk0.v457) Chunk0.v464) := PlusCell2.vfy553 z518 z551 z519 z552
theorem z554 : Bad 151 476 (.node (.node (.node Chunk0.v800 Chunk0.v43) Chunk0.v229) Chunk0.v685) := PlusCell2.vfy554 z533 z553 z531
theorem z555 : Bad 150 473 (.node (.node (.node (.node (.one 577) (.one 0)) Chunk0.v5) Chunk0.v457) Chunk0.v685) := PlusCell2.vfy555 z520
theorem z556 : Bad 150 474 (.node (.node (.node (.node (.one 578) (.one 3)) Chunk0.v93) Chunk0.v449) Chunk0.v450) := PlusCell2.vfy556 z528 z555
theorem z557 : Bad 150 474 (.node (.node Chunk0.v800 Chunk0.v8) Chunk0.v171) := PlusCell2.vfy557 z519 z555
theorem z558 : Bad 150 473 (.node (.node (.node Chunk0.v800 Chunk0.v473) Chunk0.v477) Chunk0.v814) := PlusCell2.vfy558 z519
theorem z559 : Bad 150 473 (.node (.node (.node Chunk0.v800 Chunk0.v32) Chunk0.v477) Chunk0.v483) := PlusCell2.vfy559 z519
theorem z560 : Bad 150 474 (.node (.node (.node Chunk0.v819 Chunk0.v473) Chunk0.v477) Chunk0.v483) := PlusCell2.vfy560 z558 z559
theorem z561 : Bad 147 470 (.one 582) := Fast.z20478
theorem z562 : Bad 146 469 (.one 582) := Fast.z9985
theorem z563 : Bad 147 471 (.one 583) := splitPair (by decide +kernel) z561 z562
theorem z564 : Bad 148 473 (.one 584) := splitPair (by decide +kernel) z530 z563
theorem z565 : Bad 150 475 (.node (.node (.node (.one 581) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell2.vfy565 z532 z556 z557 z560 z564
theorem z566 : Bad 151 477 (.node (.node (.node (.one 580) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell2.vfy566 z535 z542 z533 z549 z550 z554 z565 z564
theorem z567 : Bad 149 475 (.one 586) := Fast.z9979
theorem z568 : Bad 151 475 (.node (.node (.node Chunk0.v800 Chunk0.v32) Chunk0.v171) Chunk0.v483) := PlusCell2.vfy568 z518
theorem z569 : Bad 151 475 (.node (.node (.node Chunk0.v819 Chunk0.v32) Chunk0.v477) Chunk0.v483) := PlusCell2.vfy569 z518
theorem z570 : Bad 151 474 (.node (.node (.node (.node Chunk0.v767 Chunk0.v32) Chunk0.v477) Chunk0.v814) Chunk0.v194) := PlusCell2.vfy570 z519
theorem z571 : Bad 151 475 (.node (.node Chunk0.v838 Chunk0.v477) Chunk0.v814) := PlusCell2.vfy571 z518 z570
theorem z572 : Bad 151 476 (.node (.node Chunk0.v838 Chunk0.v171) Chunk0.v483) := PlusCell3.vfy572 z568 z545 z569 z571
theorem z573 : Bad 149 475 (.one 585) := splitPair (by decide +kernel) z534 z564
theorem z574 : Bad 151 477 (.node (.node (.node (.one 582) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell3.vfy574 z535 z546 z554 z572 z573
theorem z575 : Bad 151 478 (.node (.node (.one 582) (.one 3)) Chunk0.v5) := PlusCell3.vfy575 z535 z548 z566 z567 z574
theorem z576 : Bad 151 476 (.node (.node (.node Chunk0.v819 Chunk0.v8) Chunk0.v457) Chunk0.v450) := PlusCell3.vfy576 z568 z533
theorem z577 : Bad 151 477 (.node (.node (.node (.one 581) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell3.vfy577 z535 z550 z576 z547 z573
theorem z578 : Bad 151 477 (.node (.node (.node (.one 582) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell3.vfy578 z535 z565 z573
theorem z579 : Bad 150 477 (.one 587) := localOfWall (d := 150) (Sweep.w437 Fast.proved).1 (by decide)
theorem z580 : Bad 151 478 (.node (.node (.one 583) (.one 2)) Chunk0.v43) := PlusCell3.vfy580 z517 z566 z577 z567 z578 z573 z579
theorem z581 : Bad 151 479 (.node (.one 585) (.one 3)) := PlusCell3.vfy581 z517 z575 z580 z579
theorem z582 : Bad 151 480 (.one 588) := PlusCell3.vfy582 z516 z581
theorem z583 : Bad 291 939 (.one 1163) := localOfWall (d := 291) (Sweep.w872 Fast.proved).1 (by decide)
theorem z584 : Bad 290 937 (.one 1162) := localOfWall (d := 290) (Sweep.w872 Fast.proved).1 (by decide)
theorem z585 : Bad 289 935 (.one 1161) := localOfWall (d := 289) (Sweep.w872 Fast.proved).1 (by decide)
theorem z586 : Bad 291 938 (.node (.node (.one 1159) (.one 3)) Chunk0.v5) := PlusCell3.vfy586 z585
theorem z587 : Bad 291 939 (.node (.one 1162) (.one 3)) := PlusCell3.vfy587 z584 z586
theorem z588 : Bad 291 940 (.one 1165) := PlusCell3.vfy588 z583 z587
theorem z589 : Bad 286 922 (.one 1141) := localOfWall (d := 286) (Sweep.w855 Fast.proved).1 (by decide)
theorem z590 : Bad 285 920 (.one 1140) := localOfWall (d := 285) (Sweep.w855 Fast.proved).1 (by decide)
theorem z591 : Bad 284 918 (.one 1139) := localOfWall (d := 284) (Sweep.w855 Fast.proved).1 (by decide)
theorem z592 : Bad 286 921 (.node (.node (.one 1137) (.one 3)) Chunk0.v5) := PlusCell3.vfy592 z591
theorem z593 : Bad 286 922 (.node (.one 1140) (.one 3)) := PlusCell3.vfy593 z590 z592
theorem z594 : Bad 286 923 (.one 1143) := PlusCell3.vfy594 z589 z593
theorem z595 : Bad 145 460 (.one 563) := Fast.z20364
theorem z596 : Bad 144 458 (.one 562) := Fast.z20164
theorem z597 : Bad 143 455 (.one 559) := Fast.z20093
theorem z598 : Bad 142 453 (.one 558) := Fast.z10530
theorem z599 : Bad 141 451 (.one 557) := Fast.z10529
theorem z600 : Bad 140 449 (.one 556) := Fast.z10528
theorem z601 : Bad 144 453 Chunk0.v868 := PlusCell3.vfy601
theorem z602 : Bad 144 454 (.node (.node Chunk0.v870 Chunk0.v33) Chunk0.v87) := PlusCell3.vfy602 z600 z601
theorem z603 : Bad 143 452 (.node (.node Chunk0.v870 Chunk0.v229) Chunk0.v232) := PlusCell3.vfy603 z600
theorem z604 : Bad 143 453 (.node (.node (.node (.one 553) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell3.vfy604 z599 z603 z600
theorem z605 : Bad 144 455 Chunk0.v879 := PlusCell3.vfy605 z599 z602 z604
theorem z606 : Bad 143 453 (.node (.node (.node (.one 554) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell3.vfy606 z599
theorem z607 : Bad 141 451 (.one 559) := Fast.z19907
theorem z608 : Bad 143 453 (.node (.node (.node (.one 555) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell3.vfy608 z599
theorem z609 : Bad 143 454 (.node (.node (.one 556) (.one 2)) Chunk0.v43) := PlusCell3.vfy609 z598 z604 z606 z607 z608 z599
theorem z610 : Bad 142 453 (.one 560) := Fast.z20158
theorem z611 : Bad 144 456 Chunk0.v889 := PlusCell3.vfy611 z598 z605 z609 z610
theorem z612 : Bad 144 455 (.node (.node (.node (.one 556) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell3.vfy612 z598
theorem z613 : Bad 144 456 (.node (.node (.one 557) (.one 2)) Chunk0.v43) := PlusCell3.vfy613 z597 z609 z610 z612 z598
theorem z614 : Bad 143 455 (.one 561) := Fast.z20162
theorem z615 : Bad 144 457 (.node (.one 559) (.one 3)) := PlusCell3.vfy615 z597 z611 z613 z614
theorem z616 : Bad 145 455 (.node Chunk0.v868 Chunk0.v533) := PlusCell3.vfy616 z601
theorem z617 : Bad 145 456 (.node (.node (.node Chunk0.v870 Chunk0.v33) Chunk0.v87) Chunk0.v194) := PlusCell3.vfy617 z602 z616
theorem z618 : Bad 145 456 (.node (.node (.node (.node (.node (.one 551) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v539) Chunk0.v542) := PlusCell3.vfy618 z604 z605
theorem z619 : Bad 144 454 (.node (.node Chunk0.v904 Chunk0.v98) Chunk0.v239) := PlusCell3.vfy619 z599
theorem z620 : Bad 145 456 (.node (.node (.node Chunk0.v904 Chunk0.v33) Chunk0.v239) Chunk0.v550) := PlusCell3.vfy620 z619 z605
theorem z621 : Bad 145 457 (.node Chunk0.v879 Chunk0.v87) := PlusCell3.vfy621 z605 z617 z618 z620
theorem z622 : Bad 145 457 (.node (.node (.node (.node (.one 554) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell3.vfy622 z611 z618 z609
theorem z623 : Bad 144 455 (.node (.node Chunk0.v915 Chunk0.v43) Chunk0.v98) := PlusCell3.vfy623 z598 z619 z609
theorem z624 : Bad 144 454 (.node (.node (.node Chunk0.v915 Chunk0.v32) Chunk0.v171) Chunk0.v483) := PlusCell3.vfy624 z598
theorem z625 : Bad 145 456 (.node (.node (.node (.node Chunk0.v915 Chunk0.v32) Chunk0.v33) Chunk0.v483) Chunk0.v775) := PlusCell3.vfy625 z624
theorem z626 : Bad 145 457 (.node (.node (.node Chunk0.v915 Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell3.vfy626 z611 z620 z623 z625
theorem z627 : Bad 145 457 (.node (.node (.node Chunk0.v915 Chunk0.v43) Chunk0.v98) Chunk0.v239) := PlusCell3.vfy627 z611
theorem z628 : Bad 145 458 (.node Chunk0.v889 Chunk0.v33) := PlusCell3.vfy628 z611 z621 z622 z626 z627
theorem z629 : Bad 145 457 (.node (.node (.node (.node (.one 555) (.one 2)) Chunk0.v91) Chunk0.v94) Chunk0.v239) := PlusCell3.vfy629 z613
theorem z630 : Bad 145 457 (.node (.node (.node (.node (.one 555) (.one 3)) Chunk0.v91) Chunk0.v229) Chunk0.v450) := PlusCell3.vfy630 z611 z609
theorem z631 : Bad 145 455 (.node (.node (.node Chunk0.v904 Chunk0.v98) Chunk0.v458) Chunk0.v791) := PlusCell3.vfy631 z598 z599
theorem z632 : Bad 145 455 (.node (.node (.node (.node (.node (.one 554) (.one 0)) Chunk0.v473) Chunk0.v94) Chunk0.v239) Chunk0.v459) := PlusCell3.vfy632 z599 z598
theorem z633 : Bad 145 456 (.node (.node (.node Chunk0.v915 Chunk0.v43) Chunk0.v457) Chunk0.v464) := PlusCell3.vfy633 z597 z631 z598 z632
theorem z634 : Bad 141 452 (.one 560) := Fast.z19916
theorem z635 : Bad 142 454 (.one 561) := splitPair (by decide +kernel) z610 z634
theorem z636 : Bad 145 457 (.node (.node (.node Chunk0.v946 Chunk0.v43) Chunk0.v229) Chunk0.v685) := PlusCell3.vfy636 z613 z633 z611 z635
theorem z637 : Bad 144 454 (.node (.node (.node (.node (.one 554) (.one 0)) Chunk0.v5) Chunk0.v457) Chunk0.v685) := PlusCell3.vfy637 z599
theorem z638 : Bad 144 455 (.node (.node (.node (.node (.one 555) (.one 3)) Chunk0.v93) Chunk0.v449) Chunk0.v450) := PlusCell3.vfy638 z608 z637
theorem z639 : Bad 144 455 (.node (.node Chunk0.v946 Chunk0.v8) Chunk0.v171) := PlusCell3.vfy639 z598 z637 z609
theorem z640 : Bad 144 454 (.node (.node (.node Chunk0.v946 Chunk0.v473) Chunk0.v477) Chunk0.v814) := PlusCell3.vfy640 z598
theorem z641 : Bad 144 454 (.node (.node (.node Chunk0.v946 Chunk0.v32) Chunk0.v477) Chunk0.v483) := PlusCell3.vfy641 z598
theorem z642 : Bad 144 455 (.node (.node (.node Chunk0.v964 Chunk0.v473) Chunk0.v477) Chunk0.v483) := PlusCell3.vfy642 z640 z641
theorem z643 : Bad 144 456 (.node (.node (.node (.one 558) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell3.vfy643 z612 z638 z639 z642 z635
theorem z644 : Bad 143 456 (.one 563) := Fast.z20178
theorem z645 : Bad 145 458 (.node (.node (.node (.one 557) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell3.vfy645 z615 z622 z613 z629 z630 z636 z643 z635 z644
theorem z646 : Bad 145 456 (.node (.node (.node Chunk0.v946 Chunk0.v32) Chunk0.v171) Chunk0.v483) := PlusCell3.vfy646 z597
theorem z647 : Bad 145 456 (.node (.node (.node Chunk0.v964 Chunk0.v32) Chunk0.v477) Chunk0.v483) := PlusCell3.vfy647 z597
theorem z648 : Bad 145 455 (.node (.node (.node (.node Chunk0.v915 Chunk0.v32) Chunk0.v477) Chunk0.v814) Chunk0.v194) := PlusCell3.vfy648 z598
theorem z649 : Bad 145 456 (.node (.node Chunk0.v983 Chunk0.v477) Chunk0.v814) := PlusCell3.vfy649 z597 z648
theorem z650 : Bad 143 456 (.one 562) := splitPair (by decide +kernel) z614 z635
theorem z651 : Bad 145 457 (.node (.node Chunk0.v983 Chunk0.v171) Chunk0.v483) := PlusCell3.vfy651 z646 z625 z647 z649 z650
theorem z652 : Bad 145 458 (.node (.node (.node (.one 559) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell3.vfy652 z615 z626 z636 z644 z651 z650
theorem z653 : Bad 145 459 (.node (.node (.one 559) (.one 3)) Chunk0.v5) := PlusCell3.vfy653 z615 z628 z645 z644 z652
theorem z654 : Bad 145 457 (.node (.node (.node Chunk0.v964 Chunk0.v8) Chunk0.v457) Chunk0.v450) := PlusCell3.vfy654 z646 z613 z635
theorem z655 : Bad 145 458 (.node (.node (.node (.one 558) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell3.vfy655 z615 z630 z654 z627 z650
theorem z656 : Bad 145 458 (.node (.node (.node (.one 559) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell3.vfy656 z615 z643 z650
theorem z657 : Bad 144 458 (.one 564) := Fast.z20179
theorem z658 : Bad 145 459 (.node (.node (.one 560) (.one 2)) Chunk0.v43) := PlusCell3.vfy658 z596 z645 z655 z644 z656 z650 z657
theorem z659 : Bad 145 460 (.node (.one 562) (.one 3)) := PlusCell3.vfy659 z596 z653 z658 z657
theorem z660 : Bad 145 461 (.one 565) := PlusCell3.vfy660 z595 z659
theorem z661 : Bad 280 903 (.one 1118) := localOfWall (d := 280) (Sweep.w838 Fast.proved).1 (by decide)
theorem z662 : Bad 279 901 (.one 1117) := localOfWall (d := 279) (Sweep.w838 Fast.proved).1 (by decide)
theorem z663 : Bad 278 899 (.one 1116) := localOfWall (d := 278) (Sweep.w838 Fast.proved).1 (by decide)
theorem z664 : Bad 280 902 (.node (.node (.one 1114) (.one 3)) Chunk0.v5) := PlusCell3.vfy664 z663
theorem z665 : Bad 280 903 (.node (.one 1117) (.one 3)) := PlusCell3.vfy665 z662 z664
theorem z666 : Bad 280 904 (.one 1120) := PlusCell3.vfy666 z661 z665
theorem z667 : Bad 276 888 (.one 1097) := localOfWall (d := 276) (Sweep.w821 Fast.proved).1 (by decide)
theorem z668 : Bad 275 886 (.one 1096) := localOfWall (d := 275) (Sweep.w821 Fast.proved).1 (by decide)
theorem z669 : Bad 274 884 (.one 1095) := Fast.z9648
theorem z670 : Bad 276 887 (.node (.node (.one 1093) (.one 3)) Chunk0.v5) := PlusCell3.vfy670 z669
theorem z671 : Bad 276 888 (.node (.one 1096) (.one 3)) := PlusCell3.vfy671 z668 z670
theorem z672 : Bad 276 889 (.one 1099) := PlusCell3.vfy672 z667 z671
theorem z673 : Bad 140 443 (.one 541) := localOfWall (d := 140) (Sweep.w401 Fast.proved).1 (by decide)
theorem z674 : Bad 139 441 (.one 540) := Fast.z19800
theorem z675 : Bad 138 438 (.one 537) := Fast.z19730
theorem z676 : Bad 137 436 (.one 536) := Fast.z19729
theorem z677 : Bad 136 434 (.one 535) := Fast.z19728
theorem z678 : Bad 135 432 (.one 534) := Fast.z14466
theorem z679 : Bad 134 430 (.one 533) := Fast.z14440
theorem z680 : Bad 139 436 Chunk0.v1013 := PlusCell3.vfy680 z679
theorem z681 : Bad 139 437 (.node (.node Chunk0.v1015 Chunk0.v33) Chunk0.v87) := PlusCell3.vfy681 z678 z680
theorem z682 : Bad 138 435 (.node (.node Chunk0.v1015 Chunk0.v229) Chunk0.v232) := PlusCell3.vfy682 z678
theorem z683 : Bad 137 434 (.node (.node (.node (.one 531) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell3.vfy683 z678
theorem z684 : Bad 138 436 (.node (.node (.node (.one 531) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell3.vfy684 z677 z682 z683 z678
theorem z685 : Bad 139 438 Chunk0.v1027 := PlusCell3.vfy685 z677 z681 z684
theorem z686 : Bad 138 436 (.node (.node (.node (.one 532) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell3.vfy686 z677 z683
theorem z687 : Bad 136 434 (.one 537) := Fast.z14454
theorem z688 : Bad 138 436 (.node (.node (.node (.one 533) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell3.vfy688 z677
theorem z689 : Bad 138 437 (.node (.node (.one 534) (.one 2)) Chunk0.v43) := PlusCell3.vfy689 z676 z684 z686 z687 z688 z677
theorem z690 : Bad 137 436 (.one 538) := Fast.z19793
theorem z691 : Bad 139 439 Chunk0.v1037 := PlusCell3.vfy691 z676 z685 z689 z690
theorem z692 : Bad 139 438 (.node (.node (.node (.one 534) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell3.vfy692 z676
theorem z693 : Bad 139 439 (.node (.node (.one 535) (.one 2)) Chunk0.v43) := PlusCell3.vfy693 z675 z689 z690 z692 z676
theorem z694 : Bad 138 438 (.one 539) := Fast.z19798
theorem z695 : Bad 139 440 (.node (.one 537) (.one 3)) := PlusCell3.vfy695 z675 z691 z693 z694
theorem z696 : Bad 140 438 (.node Chunk0.v1013 Chunk0.v533) := PlusCell3.vfy696 z680
theorem z697 : Bad 140 439 (.node (.node (.node Chunk0.v1015 Chunk0.v33) Chunk0.v87) Chunk0.v194) := PlusCell3.vfy697 z681 z696
theorem z698 : Bad 140 439 (.node (.node (.node (.node (.node (.one 529) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v539) Chunk0.v542) := PlusCell3.vfy698 z684 z685
theorem z699 : Bad 139 437 (.node (.node Chunk0.v1052 Chunk0.v98) Chunk0.v239) := PlusCell3.vfy699 z677
theorem z700 : Bad 140 439 (.node (.node (.node Chunk0.v1052 Chunk0.v33) Chunk0.v239) Chunk0.v550) := PlusCell3.vfy700 z699 z685
theorem z701 : Bad 140 440 (.node Chunk0.v1027 Chunk0.v87) := PlusCell3.vfy701 z685 z697 z698 z700
theorem z702 : Bad 140 438 (.node (.node (.node Chunk0.v1052 Chunk0.v98) Chunk0.v458) Chunk0.v791) := PlusCell3.vfy702 z676 z677
theorem z703 : Bad 140 439 (.node (.node (.node Chunk0.v1062 Chunk0.v98) Chunk0.v539) (.node Chunk0.v458 Chunk0.v541)) := PlusCell3.vfy703 z689 z702 z685
theorem z704 : Bad 136 435 (.one 538) := Fast.z14459
theorem z705 : Bad 140 440 (.node (.node (.node (.node (.one 532) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell4.vfy705 z691 z698 z689 z703 z704
theorem z706 : Bad 137 437 (.one 540) := Fast.z19810
theorem z707 : Bad 139 438 (.node (.node Chunk0.v1071 Chunk0.v43) Chunk0.v98) := PlusCell4.vfy707 z676 z699 z689
theorem z708 : Bad 140 438 (.node (.node (.node (.node (.node (.one 533) (.one 0)) Chunk0.v32) Chunk0.v477) (.node Chunk0.v94 Chunk0.v86)) Chunk0.v550) := PlusCell4.vfy708 z676
theorem z709 : Bad 140 439 (.node (.node (.node Chunk0.v1080 Chunk0.v94) Chunk0.v239) Chunk0.v775) := PlusCell4.vfy709 z707 z708
theorem z710 : Bad 139 437 (.node (.node Chunk0.v1080 Chunk0.v171) Chunk0.v483) := PlusCell4.vfy710 z676
theorem z711 : Bad 139 437 (.node (.node (.node Chunk0.v1086 Chunk0.v32) Chunk0.v477) Chunk0.v483) := PlusCell4.vfy711 z676
theorem z712 : Bad 140 438 (.node (.node (.node Chunk0.v1080 Chunk0.v477) Chunk0.v814) Chunk0.v194) := PlusCell4.vfy712 z676
theorem z713 : Bad 140 439 (.node (.node (.node Chunk0.v1080 Chunk0.v33) Chunk0.v483) Chunk0.v775) := PlusCell4.vfy713 z710 z711 z712
theorem z714 : Bad 137 437 (.one 539) := splitPair (by decide +kernel) z690 z704
theorem z715 : Bad 140 440 (.node (.node (.node Chunk0.v1071 Chunk0.v5) Chunk0.v98) Chunk0.v239) := PlusCell4.vfy715 z691 z700 z707 z703 z709 z713 z714
theorem z716 : Bad 140 440 (.node (.node (.node Chunk0.v1071 Chunk0.v43) Chunk0.v98) Chunk0.v239) := PlusCell4.vfy716 z691 z707
theorem z717 : Bad 140 441 (.node Chunk0.v1037 Chunk0.v33) := PlusCell4.vfy717 z691 z701 z705 z706 z715 z716
theorem z718 : Bad 140 440 (.node (.node (.node (.node (.one 533) (.one 2)) Chunk0.v91) Chunk0.v94) Chunk0.v239) := PlusCell4.vfy718 z693
theorem z719 : Bad 140 440 (.node (.node (.node (.node (.one 533) (.one 3)) Chunk0.v91) Chunk0.v229) Chunk0.v450) := PlusCell4.vfy719 z691 z689 z714
theorem z720 : Bad 140 438 (.node (.node (.node (.node (.node (.one 532) (.one 0)) Chunk0.v473) Chunk0.v94) Chunk0.v239) Chunk0.v459) := PlusCell4.vfy720 z677 z676
theorem z721 : Bad 140 439 (.node (.node (.node Chunk0.v1071 Chunk0.v43) Chunk0.v457) Chunk0.v464) := PlusCell4.vfy721 z675 z702 z676 z689 z720
theorem z722 : Bad 140 438 (.node (.node Chunk0.v1117 Chunk0.v685) (.node (.node Chunk0.v449 Chunk0.v86) Chunk0.v193)) := PlusCell4.vfy722 z676
theorem z723 : Bad 140 439 (.node (.node Chunk0.v1122 (.node Chunk0.v94 Chunk0.v86)) (.node Chunk0.v685 Chunk0.v193)) := PlusCell4.vfy723 z722 z707
theorem z724 : Bad 140 438 (.node (.node Chunk0.v1117 Chunk0.v450) Chunk0.v459) := PlusCell4.vfy724 z676
theorem z725 : Bad 139 437 (.node Chunk0.v1122 Chunk0.v450) := PlusCell4.vfy725 z676
theorem z726 : Bad 140 439 (.node (.node Chunk0.v1122 Chunk0.v239) (.node Chunk0.v450 Chunk0.v193)) := PlusCell4.vfy726 z724 z725
theorem z727 : Bad 138 439 (.one 540) := splitPair (by decide +kernel) z694 z714
theorem z728 : Bad 140 440 (.node (.node (.node Chunk0.v1086 Chunk0.v43) Chunk0.v229) Chunk0.v685) := PlusCell4.vfy728 z693 z703 z721 z691 z723 z726 z714 z727
theorem z729 : Bad 139 437 (.node (.node Chunk0.v1062 Chunk0.v457) Chunk0.v685) := PlusCell4.vfy729 z677
theorem z730 : Bad 139 438 (.node (.node (.node (.node (.one 533) (.one 3)) Chunk0.v93) Chunk0.v449) Chunk0.v450) := PlusCell4.vfy730 z688 z729 z704
theorem z731 : Bad 139 438 (.node (.node Chunk0.v1086 Chunk0.v8) Chunk0.v171) := PlusCell4.vfy731 z676 z729 z689
theorem z732 : Bad 139 437 (.node (.node (.node Chunk0.v1086 Chunk0.v473) Chunk0.v477) Chunk0.v814) := PlusCell4.vfy732 z676
theorem z733 : Bad 139 438 (.node (.node (.node Chunk0.v1144 Chunk0.v473) Chunk0.v477) Chunk0.v483) := PlusCell4.vfy733 z732 z704 z711
theorem z734 : Bad 139 439 (.node (.node (.node (.one 536) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell4.vfy734 z692 z730 z731 z733 z714
theorem z735 : Bad 138 439 (.one 541) := Fast.z19811
theorem z736 : Bad 140 441 (.node (.node (.node (.one 535) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell4.vfy736 z695 z705 z693 z718 z719 z728 z706 z734 z714 z735
theorem z737 : Bad 140 439 (.node (.node (.node Chunk0.v1086 Chunk0.v32) Chunk0.v171) Chunk0.v483) := PlusCell4.vfy737 z675
theorem z738 : Bad 140 439 (.node (.node (.node Chunk0.v1144 Chunk0.v32) Chunk0.v477) Chunk0.v483) := PlusCell4.vfy738 z675 z711
theorem z739 : Bad 140 439 (.node (.node Chunk0.v1160 Chunk0.v477) Chunk0.v814) := PlusCell4.vfy739 z675 z712
theorem z740 : Bad 140 440 (.node (.node Chunk0.v1160 Chunk0.v171) Chunk0.v483) := PlusCell4.vfy740 z737 z713 z738 z726 z739 z727
theorem z741 : Bad 140 441 (.node (.node (.node (.one 537) (.one 0)) Chunk0.v43) Chunk0.v98) := PlusCell4.vfy741 z695 z715 z728 z735 z740 z727
theorem z742 : Bad 140 442 (.node (.node (.one 537) (.one 3)) Chunk0.v5) := PlusCell4.vfy742 z695 z717 z736 z735 z741
theorem z743 : Bad 140 440 (.node (.node (.node (.node (.one 534) (.one 2)) Chunk0.v91) Chunk0.v449) Chunk0.v685) := PlusCell4.vfy743 z693 z727
theorem z744 : Bad 140 440 (.node (.node (.node Chunk0.v1144 Chunk0.v8) Chunk0.v457) Chunk0.v450) := PlusCell4.vfy744 z737 z693 z714
theorem z745 : Bad 140 441 (.node (.node (.node (.one 536) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell4.vfy745 z695 z719 z743 z744 z716 z727 z735
theorem z746 : Bad 140 441 (.node (.node (.node (.one 537) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell4.vfy746 z695 z734 z727
theorem z747 : Bad 139 441 (.one 542) := Fast.z19812
theorem z748 : Bad 140 442 (.node (.node (.one 538) (.one 2)) Chunk0.v43) := PlusCell4.vfy748 z674 z736 z745 z735 z746 z727 z747
theorem z749 : Bad 140 443 (.node (.one 540) (.one 3)) := PlusCell4.vfy749 z674 z742 z748 z747
theorem z750 : Bad 140 444 (.one 543) := PlusCell4.vfy750 z673 z749
theorem z751 : Bad 270 869 (.one 1074) := localOfWall (d := 270) (Sweep.w804 Fast.proved).1 (by decide)
theorem z752 : Bad 269 867 (.one 1073) := localOfWall (d := 269) (Sweep.w804 Fast.proved).1 (by decide)
theorem z753 : Bad 268 865 (.one 1072) := Fast.z9601
theorem z754 : Bad 267 862 (.one 1069) := Fast.z9597
theorem z755 : Bad 269 865 Chunk0.v1184 := PlusCell4.vfy755 z754
theorem z756 : Bad 270 867 (.node Chunk0.v1184 Chunk0.v33) := PlusCell4.vfy756 z755
theorem z757 : Bad 270 868 (.node (.node (.one 1070) (.one 3)) Chunk0.v5) := PlusCell4.vfy757 z753 z756
theorem z758 : Bad 270 869 (.node (.one 1073) (.one 3)) := PlusCell4.vfy758 z752 z757
theorem z759 : Bad 270 870 (.one 1076) := PlusCell4.vfy759 z751 z758
theorem z760 : Bad 264 850 (.one 1051) := localOfWall (d := 264) (Sweep.w787 Fast.proved).1 (by decide)
theorem z761 : Bad 263 848 (.one 1050) := Fast.z9539
theorem z762 : Bad 262 845 (.one 1047) := Fast.z9535
theorem z763 : Bad 261 843 (.one 1046) := Fast.z9534
theorem z764 : Bad 263 846 Chunk0.v1190 := PlusCell4.vfy764 z763
theorem z765 : Bad 263 847 (.node (.one 1047) (.one 3)) := PlusCell4.vfy765 z762 z764
theorem z766 : Bad 264 848 (.node Chunk0.v1190 Chunk0.v33) := PlusCell4.vfy766 z764
theorem z767 : Bad 264 849 (.node (.node (.one 1047) (.one 3)) Chunk0.v5) := PlusCell4.vfy767 z765 z766
theorem z768 : Bad 264 849 (.node (.node (.one 1048) (.one 2)) Chunk0.v43) := PlusCell4.vfy768 z761
theorem z769 : Bad 264 850 (.node (.one 1050) (.one 3)) := PlusCell4.vfy769 z761 z767 z768
theorem z770 : Bad 264 851 (.one 1053) := PlusCell4.vfy770 z760 z769
theorem z771 : Bad 135 426 (.one 519) := localOfWall (d := 135) (Sweep.w384 Fast.proved).1 (by decide)
theorem z772 : Bad 134 424 (.one 518) := localOfWall (d := 134) (Sweep.w384 Fast.proved).1 (by decide)
theorem z773 : Bad 133 422 (.one 517) := Fast.z19490
theorem z774 : Bad 132 420 (.one 516) := Fast.z19489
theorem z775 : Bad 131 418 (.one 515) := Fast.z19438
theorem z776 : Bad 130 415 (.one 512) := Fast.z19409
theorem z777 : Bad 129 413 (.one 511) := Fast.z19374
theorem z778 : Bad 134 419 Chunk0.v1201 := PlusCell4.vfy778 z777
theorem z779 : Bad 134 420 Chunk0.v1205 := PlusCell4.vfy779 z776 z778
theorem z780 : Bad 135 421 (.node Chunk0.v1201 Chunk0.v533) := PlusCell4.vfy780 z778
theorem z781 : Bad 135 422 (.node Chunk0.v1205 Chunk0.v194) := PlusCell4.vfy781 z779 z780
theorem z782 : Bad 135 422 (.node (.node (.node Chunk0.v1209 Chunk0.v33) Chunk0.v539) Chunk0.v542) := PlusCell4.vfy782 z775
theorem z783 : Bad 134 420 (.node (.node (.node Chunk0.v1209 Chunk0.v229) Chunk0.v539) (.node Chunk0.v464 Chunk0.v541)) := PlusCell4.vfy783
theorem z784 : Bad 134 421 (.node (.node (.node (.node (.one 510) (.one 3)) Chunk0.v91) Chunk0.v229) Chunk0.v450) := PlusCell4.vfy784 z775 z783
theorem z785 : Bad 135 423 (.node (.node (.node (.node (.one 509) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v87) := PlusCell4.vfy785 z775 z781 z782 z784
theorem z786 : Bad 135 423 (.node (.node (.node (.node (.one 510) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell4.vfy786 z774 z782 z784 z775
theorem z787 : Bad 132 420 (.one 518) := Fast.z19472
theorem z788 : Bad 134 421 (.node (.node Chunk0.v1229 Chunk0.v449) Chunk0.v685) := PlusCell4.vfy788 z774
theorem z789 : Bad 134 421 (.node (.node (.node (.node (.one 511) (.one 0)) Chunk0.v43) Chunk0.v98) Chunk0.v239) := PlusCell4.vfy789 z775
theorem z790 : Bad 134 421 (.node (.node (.node (.node (.one 512) (.one 0)) Chunk0.v43) Chunk0.v457) Chunk0.v685) := PlusCell4.vfy790 z775 z774
theorem z791 : Bad 134 422 (.node (.node (.node (.one 513) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell4.vfy791 z774 z784 z788 z789 z790
theorem z792 : Bad 135 424 (.node (.node (.node (.one 512) (.one 3)) Chunk0.v5) Chunk0.v33) := PlusCell4.vfy792 z774 z785 z786 z787 z791
theorem z793 : Bad 135 423 (.node (.node Chunk0.v1229 Chunk0.v94) Chunk0.v239) := PlusCell4.vfy793 z773
theorem z794 : Bad 133 422 (.one 519) := Fast.z19473
theorem z795 : Bad 134 421 (.node (.node (.node (.node (.one 511) (.one 3)) Chunk0.v93) Chunk0.v449) Chunk0.v450) := PlusCell4.vfy795 z775
theorem z796 : Bad 134 422 (.node (.node (.node (.one 514) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell4.vfy796 z774 z795 z790
theorem z797 : Bad 135 424 (.node (.node (.node (.one 513) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell4.vfy797 z773 z786 z793 z794 z791 z787 z796 z774
theorem z798 : Bad 135 424 (.node (.node (.node (.one 514) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell4.vfy798 z773 z791 z796
theorem z799 : Bad 135 425 (.node (.node (.one 515) (.one 3)) Chunk0.v5) := PlusCell4.vfy799 z773 z792 z797 z794 z798
theorem z800 : Bad 135 424 (.node (.node (.node (.one 515) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell4.vfy800 z773 z796
theorem z801 : Bad 134 424 (.one 520) := Fast.z19474
theorem z802 : Bad 135 425 (.node (.node (.one 516) (.one 2)) Chunk0.v43) := PlusCell4.vfy802 z772 z797 z798 z794 z800 z773 z801
theorem z803 : Bad 135 426 (.node (.one 518) (.one 3)) := PlusCell4.vfy803 z772 z799 z802 z801
theorem z804 : Bad 135 427 (.one 521) := PlusCell4.vfy804 z771 z803
theorem z805 : Bad 258 831 (.one 1028) := localOfWall (d := 258) (Sweep.w770 Fast.proved).1 (by decide)
theorem z806 : Bad 257 829 (.one 1027) := Fast.z9464
theorem z807 : Bad 256 826 (.one 1024) := Fast.z9460
theorem z808 : Bad 255 824 (.one 1023) := Fast.z9459
theorem z809 : Bad 257 827 Chunk0.v1270 := PlusCell4.vfy809 z808
theorem z810 : Bad 257 828 (.node (.one 1024) (.one 3)) := PlusCell4.vfy810 z807 z809
theorem z811 : Bad 258 829 (.node Chunk0.v1270 Chunk0.v33) := PlusCell4.vfy811 z809
theorem z812 : Bad 258 830 (.node (.node (.one 1024) (.one 3)) Chunk0.v5) := PlusCell4.vfy812 z810 z811
theorem z813 : Bad 258 830 (.node (.node (.one 1025) (.one 2)) Chunk0.v43) := PlusCell4.vfy813 z806
theorem z814 : Bad 258 831 (.node (.one 1027) (.one 3)) := PlusCell4.vfy814 z806 z812 z813
theorem z815 : Bad 258 832 (.one 1030) := PlusCell4.vfy815 z805 z814
theorem z816 : Bad 253 814 (.one 1006) := localOfWall (d := 253) (Sweep.w753 Fast.proved).1 (by decide)
theorem z817 : Bad 252 812 (.one 1005) := localOfWall (d := 252) (Sweep.w753 Fast.proved).1 (by decide)
theorem z818 : Bad 251 810 (.one 1004) := Fast.z9402
theorem z819 : Bad 250 807 (.one 1001) := Fast.z9398
theorem z820 : Bad 252 810 Chunk0.v1278 := PlusCell4.vfy820 z819
theorem z821 : Bad 253 812 (.node Chunk0.v1278 Chunk0.v33) := PlusCell4.vfy821 z820
theorem z822 : Bad 253 813 (.node (.node (.one 1002) (.one 3)) Chunk0.v5) := PlusCell4.vfy822 z818 z821
theorem z823 : Bad 253 813 (.node (.node (.one 1003) (.one 2)) Chunk0.v43) := PlusCell4.vfy823 z817
theorem z824 : Bad 253 814 Chunk0.v37 := PlusCell4.vfy824 z817 z822 z823
theorem z825 : Bad 253 815 (.one 1008) := PlusCell4.vfy825 z816 z824
theorem z826 : Bad 129 407 (.one 496) := localOfWall (d := 129) (Sweep.w367 Fast.proved).1 (by decide)
theorem z827 : Bad 128 405 (.one 495) := localOfWall (d := 128) (Sweep.w367 Fast.proved).1 (by decide)
theorem z828 : Bad 127 403 (.one 494) := Fast.z19067
theorem z829 : Bad 126 400 (.one 491) := Fast.z19042
theorem z830 : Bad 125 398 (.one 490) := Fast.z19041
theorem z831 : Bad 124 396 (.one 489) := Fast.z19040
theorem z832 : Bad 123 394 (.one 488) := Fast.z14305
theorem z833 : Bad 122 391 (.one 485) := Fast.z14296
theorem z834 : Bad 127 397 Chunk0.v1288 := PlusCell4.vfy834 z833
theorem z835 : Bad 128 399 (.node Chunk0.v1288 Chunk0.v533) := PlusCell5.vfy835 z834
theorem z836 : Bad 128 400 (.node (.node (.node (.node (.node (.one 480) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v87) Chunk0.v194) := PlusCell5.vfy836 z832 z835
theorem z837 : Bad 126 397 (.node (.node (.node (.node (.one 482) (.one 3)) Chunk0.v5) Chunk0.v229) Chunk0.v232) := PlusCell5.vfy837 z832
theorem z838 : Bad 126 397 (.node (.node (.node (.node (.one 483) (.one 3)) Chunk0.v91) Chunk0.v229) Chunk0.v450) := PlusCell5.vfy838 z832
theorem z839 : Bad 126 398 (.node (.node (.node (.one 485) (.one 3)) Chunk0.v91) Chunk0.v94) := PlusCell5.vfy839 z831 z837 z838 z832
theorem z840 : Bad 128 401 (.node (.node (.node (.node (.one 483) (.one 3)) Chunk0.v5) Chunk0.v33) Chunk0.v87) := PlusCell5.vfy840 z831 z836 z839
theorem z841 : Bad 126 398 (.node (.node (.node (.one 486) (.one 2)) Chunk0.v91) Chunk0.v171) := PlusCell5.vfy841 z831 z838
theorem z842 : Bad 124 396 (.one 491) := Fast.z14327
theorem z843 : Bad 126 398 (.node (.node (.node (.one 487) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell5.vfy843 z831
theorem z844 : Bad 126 399 (.node (.node (.one 488) (.one 2)) Chunk0.v43) := PlusCell5.vfy844 z830 z839 z841 z842 z843 z831
theorem z845 : Bad 128 402 (.node (.node (.node (.one 486) (.one 3)) Chunk0.v5) Chunk0.v33) := PlusCell5.vfy845 z830 z840 z844
theorem z846 : Bad 125 398 (.one 492) := Fast.z14328
theorem z847 : Bad 127 400 (.node (.node (.node (.one 488) (.one 1)) Chunk0.v8) Chunk0.v171) := PlusCell5.vfy847 z830
theorem z848 : Bad 126 400 (.one 493) := Fast.z19065
theorem z849 : Bad 127 401 (.node (.node (.one 489) (.one 2)) Chunk0.v43) := PlusCell5.vfy849 z829 z844 z846 z847 z830 z848
end GroupCutoff.Strategy.Fast.Plus
