module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p131073 : Range bits 131073 131329 := scan_range (i:=256) (by decide +kernel)
private theorem p131329 : Range bits 131329 131585 := scan_range (i:=256) (by decide +kernel)
private theorem p131585 : Range bits 131585 131841 := scan_range (i:=256) (by decide +kernel)
private theorem p131841 : Range bits 131841 132097 := scan_range (i:=256) (by decide +kernel)
private theorem p132097 : Range bits 132097 132353 := scan_range (i:=256) (by decide +kernel)
private theorem p132353 : Range bits 132353 132609 := scan_range (i:=256) (by decide +kernel)
private theorem p132609 : Range bits 132609 132865 := scan_range (i:=256) (by decide +kernel)
private theorem p132865 : Range bits 132865 133121 := scan_range (i:=256) (by decide +kernel)
private theorem p133121 : Range bits 133121 133377 := scan_range (i:=256) (by decide +kernel)
private theorem p133377 : Range bits 133377 133633 := scan_range (i:=256) (by decide +kernel)
private theorem p133633 : Range bits 133633 133889 := scan_range (i:=256) (by decide +kernel)
private theorem p133889 : Range bits 133889 134145 := scan_range (i:=256) (by decide +kernel)
private theorem p134145 : Range bits 134145 134401 := scan_range (i:=256) (by decide +kernel)
private theorem p134401 : Range bits 134401 134657 := scan_range (i:=256) (by decide +kernel)
private theorem p134657 : Range bits 134657 134913 := scan_range (i:=256) (by decide +kernel)
private theorem p134913 : Range bits 134913 135169 := scan_range (i:=256) (by decide +kernel)
public theorem range131073 : Range bits 131073 135169 :=
  (join (join (join (join p131073 p131329) (join p131585 p131841)) (join (join p132097 p132353) (join p132609 p132865))) (join (join (join p133121 p133377) (join p133633 p133889)) (join (join p134145 p134401) (join p134657 p134913))))
#print axioms range131073
end Sun
