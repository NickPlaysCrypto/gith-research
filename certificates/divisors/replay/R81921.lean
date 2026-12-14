module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p81921 : Range bits 81921 82177 := scan_range (i:=256) (by decide +kernel)
private theorem p82177 : Range bits 82177 82433 := scan_range (i:=256) (by decide +kernel)
private theorem p82433 : Range bits 82433 82689 := scan_range (i:=256) (by decide +kernel)
private theorem p82689 : Range bits 82689 82945 := scan_range (i:=256) (by decide +kernel)
private theorem p82945 : Range bits 82945 83201 := scan_range (i:=256) (by decide +kernel)
private theorem p83201 : Range bits 83201 83457 := scan_range (i:=256) (by decide +kernel)
private theorem p83457 : Range bits 83457 83713 := scan_range (i:=256) (by decide +kernel)
private theorem p83713 : Range bits 83713 83969 := scan_range (i:=256) (by decide +kernel)
private theorem p83969 : Range bits 83969 84225 := scan_range (i:=256) (by decide +kernel)
private theorem p84225 : Range bits 84225 84481 := scan_range (i:=256) (by decide +kernel)
private theorem p84481 : Range bits 84481 84737 := scan_range (i:=256) (by decide +kernel)
private theorem p84737 : Range bits 84737 84993 := scan_range (i:=256) (by decide +kernel)
private theorem p84993 : Range bits 84993 85249 := scan_range (i:=256) (by decide +kernel)
private theorem p85249 : Range bits 85249 85505 := scan_range (i:=256) (by decide +kernel)
private theorem p85505 : Range bits 85505 85761 := scan_range (i:=256) (by decide +kernel)
private theorem p85761 : Range bits 85761 86017 := scan_range (i:=256) (by decide +kernel)
public theorem range81921 : Range bits 81921 86017 :=
  (join (join (join (join p81921 p82177) (join p82433 p82689)) (join (join p82945 p83201) (join p83457 p83713))) (join (join (join p83969 p84225) (join p84481 p84737)) (join (join p84993 p85249) (join p85505 p85761))))
#print axioms range81921
end Sun
