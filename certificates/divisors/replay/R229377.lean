module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p229377 : Range bits 229377 229633 := scan_range (i:=256) (by decide +kernel)
private theorem p229633 : Range bits 229633 229889 := scan_range (i:=256) (by decide +kernel)
private theorem p229889 : Range bits 229889 230145 := scan_range (i:=256) (by decide +kernel)
private theorem p230145 : Range bits 230145 230401 := scan_range (i:=256) (by decide +kernel)
private theorem p230401 : Range bits 230401 230657 := scan_range (i:=256) (by decide +kernel)
private theorem p230657 : Range bits 230657 230913 := scan_range (i:=256) (by decide +kernel)
private theorem p230913 : Range bits 230913 231169 := scan_range (i:=256) (by decide +kernel)
private theorem p231169 : Range bits 231169 231425 := scan_range (i:=256) (by decide +kernel)
private theorem p231425 : Range bits 231425 231681 := scan_range (i:=256) (by decide +kernel)
private theorem p231681 : Range bits 231681 231937 := scan_range (i:=256) (by decide +kernel)
private theorem p231937 : Range bits 231937 232185 := scan_range (i:=248) (by decide +kernel)
public theorem range229377 : Range bits 229377 232185 :=
  (join (join (join p229377 p229633) (join p229889 (join p230145 p230401))) (join (join p230657 (join p230913 p231169)) (join p231425 (join p231681 p231937))))
#print axioms range229377
end Sun
