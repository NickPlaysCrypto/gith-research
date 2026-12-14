module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p49153 : Range bits 49153 49409 := scan_range (i:=256) (by decide +kernel)
private theorem p49409 : Range bits 49409 49665 := scan_range (i:=256) (by decide +kernel)
private theorem p49665 : Range bits 49665 49921 := scan_range (i:=256) (by decide +kernel)
private theorem p49921 : Range bits 49921 50177 := scan_range (i:=256) (by decide +kernel)
private theorem p50177 : Range bits 50177 50433 := scan_range (i:=256) (by decide +kernel)
private theorem p50433 : Range bits 50433 50689 := scan_range (i:=256) (by decide +kernel)
private theorem p50689 : Range bits 50689 50945 := scan_range (i:=256) (by decide +kernel)
private theorem p50945 : Range bits 50945 51201 := scan_range (i:=256) (by decide +kernel)
private theorem p51201 : Range bits 51201 51457 := scan_range (i:=256) (by decide +kernel)
private theorem p51457 : Range bits 51457 51713 := scan_range (i:=256) (by decide +kernel)
private theorem p51713 : Range bits 51713 51969 := scan_range (i:=256) (by decide +kernel)
private theorem p51969 : Range bits 51969 52225 := scan_range (i:=256) (by decide +kernel)
private theorem p52225 : Range bits 52225 52481 := scan_range (i:=256) (by decide +kernel)
private theorem p52481 : Range bits 52481 52737 := scan_range (i:=256) (by decide +kernel)
private theorem p52737 : Range bits 52737 52993 := scan_range (i:=256) (by decide +kernel)
private theorem p52993 : Range bits 52993 53249 := scan_range (i:=256) (by decide +kernel)
public theorem range49153 : Range bits 49153 53249 :=
  (join (join (join (join p49153 p49409) (join p49665 p49921)) (join (join p50177 p50433) (join p50689 p50945))) (join (join (join p51201 p51457) (join p51713 p51969)) (join (join p52225 p52481) (join p52737 p52993))))
#print axioms range49153
end Sun
