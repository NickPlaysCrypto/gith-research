module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p53249 : Range bits 53249 53505 := scan_range (i:=256) (by decide +kernel)
private theorem p53505 : Range bits 53505 53761 := scan_range (i:=256) (by decide +kernel)
private theorem p53761 : Range bits 53761 54017 := scan_range (i:=256) (by decide +kernel)
private theorem p54017 : Range bits 54017 54273 := scan_range (i:=256) (by decide +kernel)
private theorem p54273 : Range bits 54273 54529 := scan_range (i:=256) (by decide +kernel)
private theorem p54529 : Range bits 54529 54785 := scan_range (i:=256) (by decide +kernel)
private theorem p54785 : Range bits 54785 55041 := scan_range (i:=256) (by decide +kernel)
private theorem p55041 : Range bits 55041 55297 := scan_range (i:=256) (by decide +kernel)
private theorem p55297 : Range bits 55297 55553 := scan_range (i:=256) (by decide +kernel)
private theorem p55553 : Range bits 55553 55809 := scan_range (i:=256) (by decide +kernel)
private theorem p55809 : Range bits 55809 56065 := scan_range (i:=256) (by decide +kernel)
private theorem p56065 : Range bits 56065 56321 := scan_range (i:=256) (by decide +kernel)
private theorem p56321 : Range bits 56321 56577 := scan_range (i:=256) (by decide +kernel)
private theorem p56577 : Range bits 56577 56833 := scan_range (i:=256) (by decide +kernel)
private theorem p56833 : Range bits 56833 57089 := scan_range (i:=256) (by decide +kernel)
private theorem p57089 : Range bits 57089 57345 := scan_range (i:=256) (by decide +kernel)
public theorem range53249 : Range bits 53249 57345 :=
  (join (join (join (join p53249 p53505) (join p53761 p54017)) (join (join p54273 p54529) (join p54785 p55041))) (join (join (join p55297 p55553) (join p55809 p56065)) (join (join p56321 p56577) (join p56833 p57089))))
#print axioms range53249
end Sun
