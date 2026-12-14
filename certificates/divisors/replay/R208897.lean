module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p208897 : Range bits 208897 209153 := scan_range (i:=256) (by decide +kernel)
private theorem p209153 : Range bits 209153 209409 := scan_range (i:=256) (by decide +kernel)
private theorem p209409 : Range bits 209409 209665 := scan_range (i:=256) (by decide +kernel)
private theorem p209665 : Range bits 209665 209921 := scan_range (i:=256) (by decide +kernel)
private theorem p209921 : Range bits 209921 210177 := scan_range (i:=256) (by decide +kernel)
private theorem p210177 : Range bits 210177 210433 := scan_range (i:=256) (by decide +kernel)
private theorem p210433 : Range bits 210433 210689 := scan_range (i:=256) (by decide +kernel)
private theorem p210689 : Range bits 210689 210945 := scan_range (i:=256) (by decide +kernel)
private theorem p210945 : Range bits 210945 211201 := scan_range (i:=256) (by decide +kernel)
private theorem p211201 : Range bits 211201 211457 := scan_range (i:=256) (by decide +kernel)
private theorem p211457 : Range bits 211457 211713 := scan_range (i:=256) (by decide +kernel)
private theorem p211713 : Range bits 211713 211969 := scan_range (i:=256) (by decide +kernel)
private theorem p211969 : Range bits 211969 212225 := scan_range (i:=256) (by decide +kernel)
private theorem p212225 : Range bits 212225 212481 := scan_range (i:=256) (by decide +kernel)
private theorem p212481 : Range bits 212481 212737 := scan_range (i:=256) (by decide +kernel)
private theorem p212737 : Range bits 212737 212993 := scan_range (i:=256) (by decide +kernel)
public theorem range208897 : Range bits 208897 212993 :=
  (join (join (join (join p208897 p209153) (join p209409 p209665)) (join (join p209921 p210177) (join p210433 p210689))) (join (join (join p210945 p211201) (join p211457 p211713)) (join (join p211969 p212225) (join p212481 p212737))))
#print axioms range208897
end Sun
