module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p159745 : Range bits 159745 160001 := scan_range (i:=256) (by decide +kernel)
private theorem p160001 : Range bits 160001 160257 := scan_range (i:=256) (by decide +kernel)
private theorem p160257 : Range bits 160257 160513 := scan_range (i:=256) (by decide +kernel)
private theorem p160513 : Range bits 160513 160769 := scan_range (i:=256) (by decide +kernel)
private theorem p160769 : Range bits 160769 161025 := scan_range (i:=256) (by decide +kernel)
private theorem p161025 : Range bits 161025 161281 := scan_range (i:=256) (by decide +kernel)
private theorem p161281 : Range bits 161281 161537 := scan_range (i:=256) (by decide +kernel)
private theorem p161537 : Range bits 161537 161793 := scan_range (i:=256) (by decide +kernel)
private theorem p161793 : Range bits 161793 162049 := scan_range (i:=256) (by decide +kernel)
private theorem p162049 : Range bits 162049 162305 := scan_range (i:=256) (by decide +kernel)
private theorem p162305 : Range bits 162305 162561 := scan_range (i:=256) (by decide +kernel)
private theorem p162561 : Range bits 162561 162817 := scan_range (i:=256) (by decide +kernel)
private theorem p162817 : Range bits 162817 163073 := scan_range (i:=256) (by decide +kernel)
private theorem p163073 : Range bits 163073 163329 := scan_range (i:=256) (by decide +kernel)
private theorem p163329 : Range bits 163329 163585 := scan_range (i:=256) (by decide +kernel)
private theorem p163585 : Range bits 163585 163841 := scan_range (i:=256) (by decide +kernel)
public theorem range159745 : Range bits 159745 163841 :=
  (join (join (join (join p159745 p160001) (join p160257 p160513)) (join (join p160769 p161025) (join p161281 p161537))) (join (join (join p161793 p162049) (join p162305 p162561)) (join (join p162817 p163073) (join p163329 p163585))))
#print axioms range159745
end Sun
