module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p90113 : Range bits 90113 90369 := scan_range (i:=256) (by decide +kernel)
private theorem p90369 : Range bits 90369 90625 := scan_range (i:=256) (by decide +kernel)
private theorem p90625 : Range bits 90625 90881 := scan_range (i:=256) (by decide +kernel)
private theorem p90881 : Range bits 90881 91137 := scan_range (i:=256) (by decide +kernel)
private theorem p91137 : Range bits 91137 91393 := scan_range (i:=256) (by decide +kernel)
private theorem p91393 : Range bits 91393 91649 := scan_range (i:=256) (by decide +kernel)
private theorem p91649 : Range bits 91649 91905 := scan_range (i:=256) (by decide +kernel)
private theorem p91905 : Range bits 91905 92161 := scan_range (i:=256) (by decide +kernel)
private theorem p92161 : Range bits 92161 92417 := scan_range (i:=256) (by decide +kernel)
private theorem p92417 : Range bits 92417 92673 := scan_range (i:=256) (by decide +kernel)
private theorem p92673 : Range bits 92673 92929 := scan_range (i:=256) (by decide +kernel)
private theorem p92929 : Range bits 92929 93185 := scan_range (i:=256) (by decide +kernel)
private theorem p93185 : Range bits 93185 93441 := scan_range (i:=256) (by decide +kernel)
private theorem p93441 : Range bits 93441 93697 := scan_range (i:=256) (by decide +kernel)
private theorem p93697 : Range bits 93697 93953 := scan_range (i:=256) (by decide +kernel)
private theorem p93953 : Range bits 93953 94209 := scan_range (i:=256) (by decide +kernel)
public theorem range90113 : Range bits 90113 94209 :=
  (join (join (join (join p90113 p90369) (join p90625 p90881)) (join (join p91137 p91393) (join p91649 p91905))) (join (join (join p92161 p92417) (join p92673 p92929)) (join (join p93185 p93441) (join p93697 p93953))))
#print axioms range90113
end Sun
