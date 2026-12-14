module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p196609 : Range bits 196609 196865 := scan_range (i:=256) (by decide +kernel)
private theorem p196865 : Range bits 196865 197121 := scan_range (i:=256) (by decide +kernel)
private theorem p197121 : Range bits 197121 197377 := scan_range (i:=256) (by decide +kernel)
private theorem p197377 : Range bits 197377 197633 := scan_range (i:=256) (by decide +kernel)
private theorem p197633 : Range bits 197633 197889 := scan_range (i:=256) (by decide +kernel)
private theorem p197889 : Range bits 197889 198145 := scan_range (i:=256) (by decide +kernel)
private theorem p198145 : Range bits 198145 198401 := scan_range (i:=256) (by decide +kernel)
private theorem p198401 : Range bits 198401 198657 := scan_range (i:=256) (by decide +kernel)
private theorem p198657 : Range bits 198657 198913 := scan_range (i:=256) (by decide +kernel)
private theorem p198913 : Range bits 198913 199169 := scan_range (i:=256) (by decide +kernel)
private theorem p199169 : Range bits 199169 199425 := scan_range (i:=256) (by decide +kernel)
private theorem p199425 : Range bits 199425 199681 := scan_range (i:=256) (by decide +kernel)
private theorem p199681 : Range bits 199681 199937 := scan_range (i:=256) (by decide +kernel)
private theorem p199937 : Range bits 199937 200193 := scan_range (i:=256) (by decide +kernel)
private theorem p200193 : Range bits 200193 200449 := scan_range (i:=256) (by decide +kernel)
private theorem p200449 : Range bits 200449 200705 := scan_range (i:=256) (by decide +kernel)
public theorem range196609 : Range bits 196609 200705 :=
  (join (join (join (join p196609 p196865) (join p197121 p197377)) (join (join p197633 p197889) (join p198145 p198401))) (join (join (join p198657 p198913) (join p199169 p199425)) (join (join p199681 p199937) (join p200193 p200449))))
#print axioms range196609
end Sun
