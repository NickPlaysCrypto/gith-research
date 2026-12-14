module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p212993 : Range bits 212993 213249 := scan_range (i:=256) (by decide +kernel)
private theorem p213249 : Range bits 213249 213505 := scan_range (i:=256) (by decide +kernel)
private theorem p213505 : Range bits 213505 213761 := scan_range (i:=256) (by decide +kernel)
private theorem p213761 : Range bits 213761 214017 := scan_range (i:=256) (by decide +kernel)
private theorem p214017 : Range bits 214017 214273 := scan_range (i:=256) (by decide +kernel)
private theorem p214273 : Range bits 214273 214529 := scan_range (i:=256) (by decide +kernel)
private theorem p214529 : Range bits 214529 214785 := scan_range (i:=256) (by decide +kernel)
private theorem p214785 : Range bits 214785 215041 := scan_range (i:=256) (by decide +kernel)
private theorem p215041 : Range bits 215041 215297 := scan_range (i:=256) (by decide +kernel)
private theorem p215297 : Range bits 215297 215553 := scan_range (i:=256) (by decide +kernel)
private theorem p215553 : Range bits 215553 215809 := scan_range (i:=256) (by decide +kernel)
private theorem p215809 : Range bits 215809 216065 := scan_range (i:=256) (by decide +kernel)
private theorem p216065 : Range bits 216065 216321 := scan_range (i:=256) (by decide +kernel)
private theorem p216321 : Range bits 216321 216577 := scan_range (i:=256) (by decide +kernel)
private theorem p216577 : Range bits 216577 216833 := scan_range (i:=256) (by decide +kernel)
private theorem p216833 : Range bits 216833 217089 := scan_range (i:=256) (by decide +kernel)
public theorem range212993 : Range bits 212993 217089 :=
  (join (join (join (join p212993 p213249) (join p213505 p213761)) (join (join p214017 p214273) (join p214529 p214785))) (join (join (join p215041 p215297) (join p215553 p215809)) (join (join p216065 p216321) (join p216577 p216833))))
#print axioms range212993
end Sun
