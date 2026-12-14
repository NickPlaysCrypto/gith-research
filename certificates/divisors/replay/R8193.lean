module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p8193 : Range bits 8193 8449 := scan_range (i:=256) (by decide +kernel)
private theorem p8449 : Range bits 8449 8705 := scan_range (i:=256) (by decide +kernel)
private theorem p8705 : Range bits 8705 8961 := scan_range (i:=256) (by decide +kernel)
private theorem p8961 : Range bits 8961 9217 := scan_range (i:=256) (by decide +kernel)
private theorem p9217 : Range bits 9217 9473 := scan_range (i:=256) (by decide +kernel)
private theorem p9473 : Range bits 9473 9729 := scan_range (i:=256) (by decide +kernel)
private theorem p9729 : Range bits 9729 9985 := scan_range (i:=256) (by decide +kernel)
private theorem p9985 : Range bits 9985 10241 := scan_range (i:=256) (by decide +kernel)
private theorem p10241 : Range bits 10241 10497 := scan_range (i:=256) (by decide +kernel)
private theorem p10497 : Range bits 10497 10753 := scan_range (i:=256) (by decide +kernel)
private theorem p10753 : Range bits 10753 11009 := scan_range (i:=256) (by decide +kernel)
private theorem p11009 : Range bits 11009 11265 := scan_range (i:=256) (by decide +kernel)
private theorem p11265 : Range bits 11265 11521 := scan_range (i:=256) (by decide +kernel)
private theorem p11521 : Range bits 11521 11777 := scan_range (i:=256) (by decide +kernel)
private theorem p11777 : Range bits 11777 12033 := scan_range (i:=256) (by decide +kernel)
private theorem p12033 : Range bits 12033 12289 := scan_range (i:=256) (by decide +kernel)
public theorem range8193 : Range bits 8193 12289 :=
  (join (join (join (join p8193 p8449) (join p8705 p8961)) (join (join p9217 p9473) (join p9729 p9985))) (join (join (join p10241 p10497) (join p10753 p11009)) (join (join p11265 p11521) (join p11777 p12033))))
#print axioms range8193
end Sun
