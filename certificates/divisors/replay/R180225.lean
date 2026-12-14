module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p180225 : Range bits 180225 180481 := scan_range (i:=256) (by decide +kernel)
private theorem p180481 : Range bits 180481 180737 := scan_range (i:=256) (by decide +kernel)
private theorem p180737 : Range bits 180737 180993 := scan_range (i:=256) (by decide +kernel)
private theorem p180993 : Range bits 180993 181249 := scan_range (i:=256) (by decide +kernel)
private theorem p181249 : Range bits 181249 181505 := scan_range (i:=256) (by decide +kernel)
private theorem p181505 : Range bits 181505 181761 := scan_range (i:=256) (by decide +kernel)
private theorem p181761 : Range bits 181761 182017 := scan_range (i:=256) (by decide +kernel)
private theorem p182017 : Range bits 182017 182273 := scan_range (i:=256) (by decide +kernel)
private theorem p182273 : Range bits 182273 182529 := scan_range (i:=256) (by decide +kernel)
private theorem p182529 : Range bits 182529 182785 := scan_range (i:=256) (by decide +kernel)
private theorem p182785 : Range bits 182785 183041 := scan_range (i:=256) (by decide +kernel)
private theorem p183041 : Range bits 183041 183297 := scan_range (i:=256) (by decide +kernel)
private theorem p183297 : Range bits 183297 183553 := scan_range (i:=256) (by decide +kernel)
private theorem p183553 : Range bits 183553 183809 := scan_range (i:=256) (by decide +kernel)
private theorem p183809 : Range bits 183809 184065 := scan_range (i:=256) (by decide +kernel)
private theorem p184065 : Range bits 184065 184321 := scan_range (i:=256) (by decide +kernel)
public theorem range180225 : Range bits 180225 184321 :=
  (join (join (join (join p180225 p180481) (join p180737 p180993)) (join (join p181249 p181505) (join p181761 p182017))) (join (join (join p182273 p182529) (join p182785 p183041)) (join (join p183297 p183553) (join p183809 p184065))))
#print axioms range180225
end Sun
