module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p1 : Range bits 1 257 := scan_range (i:=256) (by decide +kernel)
private theorem p257 : Range bits 257 513 := scan_range (i:=256) (by decide +kernel)
private theorem p513 : Range bits 513 769 := scan_range (i:=256) (by decide +kernel)
private theorem p769 : Range bits 769 1025 := scan_range (i:=256) (by decide +kernel)
private theorem p1025 : Range bits 1025 1281 := scan_range (i:=256) (by decide +kernel)
private theorem p1281 : Range bits 1281 1537 := scan_range (i:=256) (by decide +kernel)
private theorem p1537 : Range bits 1537 1793 := scan_range (i:=256) (by decide +kernel)
private theorem p1793 : Range bits 1793 2049 := scan_range (i:=256) (by decide +kernel)
private theorem p2049 : Range bits 2049 2305 := scan_range (i:=256) (by decide +kernel)
private theorem p2305 : Range bits 2305 2561 := scan_range (i:=256) (by decide +kernel)
private theorem p2561 : Range bits 2561 2817 := scan_range (i:=256) (by decide +kernel)
private theorem p2817 : Range bits 2817 3073 := scan_range (i:=256) (by decide +kernel)
private theorem p3073 : Range bits 3073 3329 := scan_range (i:=256) (by decide +kernel)
private theorem p3329 : Range bits 3329 3585 := scan_range (i:=256) (by decide +kernel)
private theorem p3585 : Range bits 3585 3841 := scan_range (i:=256) (by decide +kernel)
private theorem p3841 : Range bits 3841 4097 := scan_range (i:=256) (by decide +kernel)
public theorem range1 : Range bits 1 4097 :=
  (join (join (join (join p1 p257) (join p513 p769)) (join (join p1025 p1281) (join p1537 p1793))) (join (join (join p2049 p2305) (join p2561 p2817)) (join (join p3073 p3329) (join p3585 p3841))))
#print axioms range1
end Sun
