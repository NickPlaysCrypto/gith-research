module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p118785 : Range bits 118785 119041 := scan_range (i:=256) (by decide +kernel)
private theorem p119041 : Range bits 119041 119297 := scan_range (i:=256) (by decide +kernel)
private theorem p119297 : Range bits 119297 119553 := scan_range (i:=256) (by decide +kernel)
private theorem p119553 : Range bits 119553 119809 := scan_range (i:=256) (by decide +kernel)
private theorem p119809 : Range bits 119809 120065 := scan_range (i:=256) (by decide +kernel)
private theorem p120065 : Range bits 120065 120321 := scan_range (i:=256) (by decide +kernel)
private theorem p120321 : Range bits 120321 120577 := scan_range (i:=256) (by decide +kernel)
private theorem p120577 : Range bits 120577 120833 := scan_range (i:=256) (by decide +kernel)
private theorem p120833 : Range bits 120833 121089 := scan_range (i:=256) (by decide +kernel)
private theorem p121089 : Range bits 121089 121345 := scan_range (i:=256) (by decide +kernel)
private theorem p121345 : Range bits 121345 121601 := scan_range (i:=256) (by decide +kernel)
private theorem p121601 : Range bits 121601 121857 := scan_range (i:=256) (by decide +kernel)
private theorem p121857 : Range bits 121857 122113 := scan_range (i:=256) (by decide +kernel)
private theorem p122113 : Range bits 122113 122369 := scan_range (i:=256) (by decide +kernel)
private theorem p122369 : Range bits 122369 122625 := scan_range (i:=256) (by decide +kernel)
private theorem p122625 : Range bits 122625 122881 := scan_range (i:=256) (by decide +kernel)
public theorem range118785 : Range bits 118785 122881 :=
  (join (join (join (join p118785 p119041) (join p119297 p119553)) (join (join p119809 p120065) (join p120321 p120577))) (join (join (join p120833 p121089) (join p121345 p121601)) (join (join p121857 p122113) (join p122369 p122625))))
#print axioms range118785
end Sun
