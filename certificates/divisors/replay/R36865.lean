module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p36865 : Range bits 36865 37121 := scan_range (i:=256) (by decide +kernel)
private theorem p37121 : Range bits 37121 37377 := scan_range (i:=256) (by decide +kernel)
private theorem p37377 : Range bits 37377 37633 := scan_range (i:=256) (by decide +kernel)
private theorem p37633 : Range bits 37633 37889 := scan_range (i:=256) (by decide +kernel)
private theorem p37889 : Range bits 37889 38145 := scan_range (i:=256) (by decide +kernel)
private theorem p38145 : Range bits 38145 38401 := scan_range (i:=256) (by decide +kernel)
private theorem p38401 : Range bits 38401 38657 := scan_range (i:=256) (by decide +kernel)
private theorem p38657 : Range bits 38657 38913 := scan_range (i:=256) (by decide +kernel)
private theorem p38913 : Range bits 38913 39169 := scan_range (i:=256) (by decide +kernel)
private theorem p39169 : Range bits 39169 39425 := scan_range (i:=256) (by decide +kernel)
private theorem p39425 : Range bits 39425 39681 := scan_range (i:=256) (by decide +kernel)
private theorem p39681 : Range bits 39681 39937 := scan_range (i:=256) (by decide +kernel)
private theorem p39937 : Range bits 39937 40193 := scan_range (i:=256) (by decide +kernel)
private theorem p40193 : Range bits 40193 40449 := scan_range (i:=256) (by decide +kernel)
private theorem p40449 : Range bits 40449 40705 := scan_range (i:=256) (by decide +kernel)
private theorem p40705 : Range bits 40705 40961 := scan_range (i:=256) (by decide +kernel)
public theorem range36865 : Range bits 36865 40961 :=
  (join (join (join (join p36865 p37121) (join p37377 p37633)) (join (join p37889 p38145) (join p38401 p38657))) (join (join (join p38913 p39169) (join p39425 p39681)) (join (join p39937 p40193) (join p40449 p40705))))
#print axioms range36865
end Sun
