module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p143361 : Range bits 143361 143617 := scan_range (i:=256) (by decide +kernel)
private theorem p143617 : Range bits 143617 143873 := scan_range (i:=256) (by decide +kernel)
private theorem p143873 : Range bits 143873 144129 := scan_range (i:=256) (by decide +kernel)
private theorem p144129 : Range bits 144129 144385 := scan_range (i:=256) (by decide +kernel)
private theorem p144385 : Range bits 144385 144641 := scan_range (i:=256) (by decide +kernel)
private theorem p144641 : Range bits 144641 144897 := scan_range (i:=256) (by decide +kernel)
private theorem p144897 : Range bits 144897 145153 := scan_range (i:=256) (by decide +kernel)
private theorem p145153 : Range bits 145153 145409 := scan_range (i:=256) (by decide +kernel)
private theorem p145409 : Range bits 145409 145665 := scan_range (i:=256) (by decide +kernel)
private theorem p145665 : Range bits 145665 145921 := scan_range (i:=256) (by decide +kernel)
private theorem p145921 : Range bits 145921 146177 := scan_range (i:=256) (by decide +kernel)
private theorem p146177 : Range bits 146177 146433 := scan_range (i:=256) (by decide +kernel)
private theorem p146433 : Range bits 146433 146689 := scan_range (i:=256) (by decide +kernel)
private theorem p146689 : Range bits 146689 146945 := scan_range (i:=256) (by decide +kernel)
private theorem p146945 : Range bits 146945 147201 := scan_range (i:=256) (by decide +kernel)
private theorem p147201 : Range bits 147201 147457 := scan_range (i:=256) (by decide +kernel)
public theorem range143361 : Range bits 143361 147457 :=
  (join (join (join (join p143361 p143617) (join p143873 p144129)) (join (join p144385 p144641) (join p144897 p145153))) (join (join (join p145409 p145665) (join p145921 p146177)) (join (join p146433 p146689) (join p146945 p147201))))
#print axioms range143361
end Sun
