module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p40961 : Range bits 40961 41217 := scan_range (i:=256) (by decide +kernel)
private theorem p41217 : Range bits 41217 41473 := scan_range (i:=256) (by decide +kernel)
private theorem p41473 : Range bits 41473 41729 := scan_range (i:=256) (by decide +kernel)
private theorem p41729 : Range bits 41729 41985 := scan_range (i:=256) (by decide +kernel)
private theorem p41985 : Range bits 41985 42241 := scan_range (i:=256) (by decide +kernel)
private theorem p42241 : Range bits 42241 42497 := scan_range (i:=256) (by decide +kernel)
private theorem p42497 : Range bits 42497 42753 := scan_range (i:=256) (by decide +kernel)
private theorem p42753 : Range bits 42753 43009 := scan_range (i:=256) (by decide +kernel)
private theorem p43009 : Range bits 43009 43265 := scan_range (i:=256) (by decide +kernel)
private theorem p43265 : Range bits 43265 43521 := scan_range (i:=256) (by decide +kernel)
private theorem p43521 : Range bits 43521 43777 := scan_range (i:=256) (by decide +kernel)
private theorem p43777 : Range bits 43777 44033 := scan_range (i:=256) (by decide +kernel)
private theorem p44033 : Range bits 44033 44289 := scan_range (i:=256) (by decide +kernel)
private theorem p44289 : Range bits 44289 44545 := scan_range (i:=256) (by decide +kernel)
private theorem p44545 : Range bits 44545 44801 := scan_range (i:=256) (by decide +kernel)
private theorem p44801 : Range bits 44801 45057 := scan_range (i:=256) (by decide +kernel)
public theorem range40961 : Range bits 40961 45057 :=
  (join (join (join (join p40961 p41217) (join p41473 p41729)) (join (join p41985 p42241) (join p42497 p42753))) (join (join (join p43009 p43265) (join p43521 p43777)) (join (join p44033 p44289) (join p44545 p44801))))
#print axioms range40961
end Sun
