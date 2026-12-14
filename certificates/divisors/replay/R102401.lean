module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p102401 : Range bits 102401 102657 := scan_range (i:=256) (by decide +kernel)
private theorem p102657 : Range bits 102657 102913 := scan_range (i:=256) (by decide +kernel)
private theorem p102913 : Range bits 102913 103169 := scan_range (i:=256) (by decide +kernel)
private theorem p103169 : Range bits 103169 103425 := scan_range (i:=256) (by decide +kernel)
private theorem p103425 : Range bits 103425 103681 := scan_range (i:=256) (by decide +kernel)
private theorem p103681 : Range bits 103681 103937 := scan_range (i:=256) (by decide +kernel)
private theorem p103937 : Range bits 103937 104193 := scan_range (i:=256) (by decide +kernel)
private theorem p104193 : Range bits 104193 104449 := scan_range (i:=256) (by decide +kernel)
private theorem p104449 : Range bits 104449 104705 := scan_range (i:=256) (by decide +kernel)
private theorem p104705 : Range bits 104705 104961 := scan_range (i:=256) (by decide +kernel)
private theorem p104961 : Range bits 104961 105217 := scan_range (i:=256) (by decide +kernel)
private theorem p105217 : Range bits 105217 105473 := scan_range (i:=256) (by decide +kernel)
private theorem p105473 : Range bits 105473 105729 := scan_range (i:=256) (by decide +kernel)
private theorem p105729 : Range bits 105729 105985 := scan_range (i:=256) (by decide +kernel)
private theorem p105985 : Range bits 105985 106241 := scan_range (i:=256) (by decide +kernel)
private theorem p106241 : Range bits 106241 106497 := scan_range (i:=256) (by decide +kernel)
public theorem range102401 : Range bits 102401 106497 :=
  (join (join (join (join p102401 p102657) (join p102913 p103169)) (join (join p103425 p103681) (join p103937 p104193))) (join (join (join p104449 p104705) (join p104961 p105217)) (join (join p105473 p105729) (join p105985 p106241))))
#print axioms range102401
end Sun
