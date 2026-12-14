module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p163841 : Range bits 163841 164097 := scan_range (i:=256) (by decide +kernel)
private theorem p164097 : Range bits 164097 164353 := scan_range (i:=256) (by decide +kernel)
private theorem p164353 : Range bits 164353 164609 := scan_range (i:=256) (by decide +kernel)
private theorem p164609 : Range bits 164609 164865 := scan_range (i:=256) (by decide +kernel)
private theorem p164865 : Range bits 164865 165121 := scan_range (i:=256) (by decide +kernel)
private theorem p165121 : Range bits 165121 165377 := scan_range (i:=256) (by decide +kernel)
private theorem p165377 : Range bits 165377 165633 := scan_range (i:=256) (by decide +kernel)
private theorem p165633 : Range bits 165633 165889 := scan_range (i:=256) (by decide +kernel)
private theorem p165889 : Range bits 165889 166145 := scan_range (i:=256) (by decide +kernel)
private theorem p166145 : Range bits 166145 166401 := scan_range (i:=256) (by decide +kernel)
private theorem p166401 : Range bits 166401 166657 := scan_range (i:=256) (by decide +kernel)
private theorem p166657 : Range bits 166657 166913 := scan_range (i:=256) (by decide +kernel)
private theorem p166913 : Range bits 166913 167169 := scan_range (i:=256) (by decide +kernel)
private theorem p167169 : Range bits 167169 167425 := scan_range (i:=256) (by decide +kernel)
private theorem p167425 : Range bits 167425 167681 := scan_range (i:=256) (by decide +kernel)
private theorem p167681 : Range bits 167681 167937 := scan_range (i:=256) (by decide +kernel)
public theorem range163841 : Range bits 163841 167937 :=
  (join (join (join (join p163841 p164097) (join p164353 p164609)) (join (join p164865 p165121) (join p165377 p165633))) (join (join (join p165889 p166145) (join p166401 p166657)) (join (join p166913 p167169) (join p167425 p167681))))
#print axioms range163841
end Sun
