module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p20481 : Range bits 20481 20737 := scan_range (i:=256) (by decide +kernel)
private theorem p20737 : Range bits 20737 20993 := scan_range (i:=256) (by decide +kernel)
private theorem p20993 : Range bits 20993 21249 := scan_range (i:=256) (by decide +kernel)
private theorem p21249 : Range bits 21249 21505 := scan_range (i:=256) (by decide +kernel)
private theorem p21505 : Range bits 21505 21761 := scan_range (i:=256) (by decide +kernel)
private theorem p21761 : Range bits 21761 22017 := scan_range (i:=256) (by decide +kernel)
private theorem p22017 : Range bits 22017 22273 := scan_range (i:=256) (by decide +kernel)
private theorem p22273 : Range bits 22273 22529 := scan_range (i:=256) (by decide +kernel)
private theorem p22529 : Range bits 22529 22785 := scan_range (i:=256) (by decide +kernel)
private theorem p22785 : Range bits 22785 23041 := scan_range (i:=256) (by decide +kernel)
private theorem p23041 : Range bits 23041 23297 := scan_range (i:=256) (by decide +kernel)
private theorem p23297 : Range bits 23297 23553 := scan_range (i:=256) (by decide +kernel)
private theorem p23553 : Range bits 23553 23809 := scan_range (i:=256) (by decide +kernel)
private theorem p23809 : Range bits 23809 24065 := scan_range (i:=256) (by decide +kernel)
private theorem p24065 : Range bits 24065 24321 := scan_range (i:=256) (by decide +kernel)
private theorem p24321 : Range bits 24321 24577 := scan_range (i:=256) (by decide +kernel)
public theorem range20481 : Range bits 20481 24577 :=
  (join (join (join (join p20481 p20737) (join p20993 p21249)) (join (join p21505 p21761) (join p22017 p22273))) (join (join (join p22529 p22785) (join p23041 p23297)) (join (join p23553 p23809) (join p24065 p24321))))
#print axioms range20481
end Sun
