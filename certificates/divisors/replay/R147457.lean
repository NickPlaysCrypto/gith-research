module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p147457 : Range bits 147457 147713 := scan_range (i:=256) (by decide +kernel)
private theorem p147713 : Range bits 147713 147969 := scan_range (i:=256) (by decide +kernel)
private theorem p147969 : Range bits 147969 148225 := scan_range (i:=256) (by decide +kernel)
private theorem p148225 : Range bits 148225 148481 := scan_range (i:=256) (by decide +kernel)
private theorem p148481 : Range bits 148481 148737 := scan_range (i:=256) (by decide +kernel)
private theorem p148737 : Range bits 148737 148993 := scan_range (i:=256) (by decide +kernel)
private theorem p148993 : Range bits 148993 149249 := scan_range (i:=256) (by decide +kernel)
private theorem p149249 : Range bits 149249 149505 := scan_range (i:=256) (by decide +kernel)
private theorem p149505 : Range bits 149505 149761 := scan_range (i:=256) (by decide +kernel)
private theorem p149761 : Range bits 149761 150017 := scan_range (i:=256) (by decide +kernel)
private theorem p150017 : Range bits 150017 150273 := scan_range (i:=256) (by decide +kernel)
private theorem p150273 : Range bits 150273 150529 := scan_range (i:=256) (by decide +kernel)
private theorem p150529 : Range bits 150529 150785 := scan_range (i:=256) (by decide +kernel)
private theorem p150785 : Range bits 150785 151041 := scan_range (i:=256) (by decide +kernel)
private theorem p151041 : Range bits 151041 151297 := scan_range (i:=256) (by decide +kernel)
private theorem p151297 : Range bits 151297 151553 := scan_range (i:=256) (by decide +kernel)
public theorem range147457 : Range bits 147457 151553 :=
  (join (join (join (join p147457 p147713) (join p147969 p148225)) (join (join p148481 p148737) (join p148993 p149249))) (join (join (join p149505 p149761) (join p150017 p150273)) (join (join p150529 p150785) (join p151041 p151297))))
#print axioms range147457
end Sun
