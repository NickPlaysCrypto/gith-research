module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p167937 : Range bits 167937 168193 := scan_range (i:=256) (by decide +kernel)
private theorem p168193 : Range bits 168193 168449 := scan_range (i:=256) (by decide +kernel)
private theorem p168449 : Range bits 168449 168705 := scan_range (i:=256) (by decide +kernel)
private theorem p168705 : Range bits 168705 168961 := scan_range (i:=256) (by decide +kernel)
private theorem p168961 : Range bits 168961 169217 := scan_range (i:=256) (by decide +kernel)
private theorem p169217 : Range bits 169217 169473 := scan_range (i:=256) (by decide +kernel)
private theorem p169473 : Range bits 169473 169729 := scan_range (i:=256) (by decide +kernel)
private theorem p169729 : Range bits 169729 169985 := scan_range (i:=256) (by decide +kernel)
private theorem p169985 : Range bits 169985 170241 := scan_range (i:=256) (by decide +kernel)
private theorem p170241 : Range bits 170241 170497 := scan_range (i:=256) (by decide +kernel)
private theorem p170497 : Range bits 170497 170753 := scan_range (i:=256) (by decide +kernel)
private theorem p170753 : Range bits 170753 171009 := scan_range (i:=256) (by decide +kernel)
private theorem p171009 : Range bits 171009 171265 := scan_range (i:=256) (by decide +kernel)
private theorem p171265 : Range bits 171265 171521 := scan_range (i:=256) (by decide +kernel)
private theorem p171521 : Range bits 171521 171777 := scan_range (i:=256) (by decide +kernel)
private theorem p171777 : Range bits 171777 172033 := scan_range (i:=256) (by decide +kernel)
public theorem range167937 : Range bits 167937 172033 :=
  (join (join (join (join p167937 p168193) (join p168449 p168705)) (join (join p168961 p169217) (join p169473 p169729))) (join (join (join p169985 p170241) (join p170497 p170753)) (join (join p171009 p171265) (join p171521 p171777))))
#print axioms range167937
end Sun
