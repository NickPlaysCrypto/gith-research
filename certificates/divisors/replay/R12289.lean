module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p12289 : Range bits 12289 12545 := scan_range (i:=256) (by decide +kernel)
private theorem p12545 : Range bits 12545 12801 := scan_range (i:=256) (by decide +kernel)
private theorem p12801 : Range bits 12801 13057 := scan_range (i:=256) (by decide +kernel)
private theorem p13057 : Range bits 13057 13313 := scan_range (i:=256) (by decide +kernel)
private theorem p13313 : Range bits 13313 13569 := scan_range (i:=256) (by decide +kernel)
private theorem p13569 : Range bits 13569 13825 := scan_range (i:=256) (by decide +kernel)
private theorem p13825 : Range bits 13825 14081 := scan_range (i:=256) (by decide +kernel)
private theorem p14081 : Range bits 14081 14337 := scan_range (i:=256) (by decide +kernel)
private theorem p14337 : Range bits 14337 14593 := scan_range (i:=256) (by decide +kernel)
private theorem p14593 : Range bits 14593 14849 := scan_range (i:=256) (by decide +kernel)
private theorem p14849 : Range bits 14849 15105 := scan_range (i:=256) (by decide +kernel)
private theorem p15105 : Range bits 15105 15361 := scan_range (i:=256) (by decide +kernel)
private theorem p15361 : Range bits 15361 15617 := scan_range (i:=256) (by decide +kernel)
private theorem p15617 : Range bits 15617 15873 := scan_range (i:=256) (by decide +kernel)
private theorem p15873 : Range bits 15873 16129 := scan_range (i:=256) (by decide +kernel)
private theorem p16129 : Range bits 16129 16385 := scan_range (i:=256) (by decide +kernel)
public theorem range12289 : Range bits 12289 16385 :=
  (join (join (join (join p12289 p12545) (join p12801 p13057)) (join (join p13313 p13569) (join p13825 p14081))) (join (join (join p14337 p14593) (join p14849 p15105)) (join (join p15361 p15617) (join p15873 p16129))))
#print axioms range12289
end Sun
