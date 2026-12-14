module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p139265 : Range bits 139265 139521 := scan_range (i:=256) (by decide +kernel)
private theorem p139521 : Range bits 139521 139777 := scan_range (i:=256) (by decide +kernel)
private theorem p139777 : Range bits 139777 140033 := scan_range (i:=256) (by decide +kernel)
private theorem p140033 : Range bits 140033 140289 := scan_range (i:=256) (by decide +kernel)
private theorem p140289 : Range bits 140289 140545 := scan_range (i:=256) (by decide +kernel)
private theorem p140545 : Range bits 140545 140801 := scan_range (i:=256) (by decide +kernel)
private theorem p140801 : Range bits 140801 141057 := scan_range (i:=256) (by decide +kernel)
private theorem p141057 : Range bits 141057 141313 := scan_range (i:=256) (by decide +kernel)
private theorem p141313 : Range bits 141313 141569 := scan_range (i:=256) (by decide +kernel)
private theorem p141569 : Range bits 141569 141825 := scan_range (i:=256) (by decide +kernel)
private theorem p141825 : Range bits 141825 142081 := scan_range (i:=256) (by decide +kernel)
private theorem p142081 : Range bits 142081 142337 := scan_range (i:=256) (by decide +kernel)
private theorem p142337 : Range bits 142337 142593 := scan_range (i:=256) (by decide +kernel)
private theorem p142593 : Range bits 142593 142849 := scan_range (i:=256) (by decide +kernel)
private theorem p142849 : Range bits 142849 143105 := scan_range (i:=256) (by decide +kernel)
private theorem p143105 : Range bits 143105 143361 := scan_range (i:=256) (by decide +kernel)
public theorem range139265 : Range bits 139265 143361 :=
  (join (join (join (join p139265 p139521) (join p139777 p140033)) (join (join p140289 p140545) (join p140801 p141057))) (join (join (join p141313 p141569) (join p141825 p142081)) (join (join p142337 p142593) (join p142849 p143105))))
#print axioms range139265
end Sun
