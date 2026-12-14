module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p4097 : Range bits 4097 4353 := scan_range (i:=256) (by decide +kernel)
private theorem p4353 : Range bits 4353 4609 := scan_range (i:=256) (by decide +kernel)
private theorem p4609 : Range bits 4609 4865 := scan_range (i:=256) (by decide +kernel)
private theorem p4865 : Range bits 4865 5121 := scan_range (i:=256) (by decide +kernel)
private theorem p5121 : Range bits 5121 5377 := scan_range (i:=256) (by decide +kernel)
private theorem p5377 : Range bits 5377 5633 := scan_range (i:=256) (by decide +kernel)
private theorem p5633 : Range bits 5633 5889 := scan_range (i:=256) (by decide +kernel)
private theorem p5889 : Range bits 5889 6145 := scan_range (i:=256) (by decide +kernel)
private theorem p6145 : Range bits 6145 6401 := scan_range (i:=256) (by decide +kernel)
private theorem p6401 : Range bits 6401 6657 := scan_range (i:=256) (by decide +kernel)
private theorem p6657 : Range bits 6657 6913 := scan_range (i:=256) (by decide +kernel)
private theorem p6913 : Range bits 6913 7169 := scan_range (i:=256) (by decide +kernel)
private theorem p7169 : Range bits 7169 7425 := scan_range (i:=256) (by decide +kernel)
private theorem p7425 : Range bits 7425 7681 := scan_range (i:=256) (by decide +kernel)
private theorem p7681 : Range bits 7681 7937 := scan_range (i:=256) (by decide +kernel)
private theorem p7937 : Range bits 7937 8193 := scan_range (i:=256) (by decide +kernel)
public theorem range4097 : Range bits 4097 8193 :=
  (join (join (join (join p4097 p4353) (join p4609 p4865)) (join (join p5121 p5377) (join p5633 p5889))) (join (join (join p6145 p6401) (join p6657 p6913)) (join (join p7169 p7425) (join p7681 p7937))))
#print axioms range4097
end Sun
