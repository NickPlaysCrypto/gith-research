module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p192513 : Range bits 192513 192769 := scan_range (i:=256) (by decide +kernel)
private theorem p192769 : Range bits 192769 193025 := scan_range (i:=256) (by decide +kernel)
private theorem p193025 : Range bits 193025 193281 := scan_range (i:=256) (by decide +kernel)
private theorem p193281 : Range bits 193281 193537 := scan_range (i:=256) (by decide +kernel)
private theorem p193537 : Range bits 193537 193793 := scan_range (i:=256) (by decide +kernel)
private theorem p193793 : Range bits 193793 194049 := scan_range (i:=256) (by decide +kernel)
private theorem p194049 : Range bits 194049 194305 := scan_range (i:=256) (by decide +kernel)
private theorem p194305 : Range bits 194305 194561 := scan_range (i:=256) (by decide +kernel)
private theorem p194561 : Range bits 194561 194817 := scan_range (i:=256) (by decide +kernel)
private theorem p194817 : Range bits 194817 195073 := scan_range (i:=256) (by decide +kernel)
private theorem p195073 : Range bits 195073 195329 := scan_range (i:=256) (by decide +kernel)
private theorem p195329 : Range bits 195329 195585 := scan_range (i:=256) (by decide +kernel)
private theorem p195585 : Range bits 195585 195841 := scan_range (i:=256) (by decide +kernel)
private theorem p195841 : Range bits 195841 196097 := scan_range (i:=256) (by decide +kernel)
private theorem p196097 : Range bits 196097 196353 := scan_range (i:=256) (by decide +kernel)
private theorem p196353 : Range bits 196353 196609 := scan_range (i:=256) (by decide +kernel)
public theorem range192513 : Range bits 192513 196609 :=
  (join (join (join (join p192513 p192769) (join p193025 p193281)) (join (join p193537 p193793) (join p194049 p194305))) (join (join (join p194561 p194817) (join p195073 p195329)) (join (join p195585 p195841) (join p196097 p196353))))
#print axioms range192513
end Sun
