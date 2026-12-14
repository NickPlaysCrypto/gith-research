module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p86017 : Range bits 86017 86273 := scan_range (i:=256) (by decide +kernel)
private theorem p86273 : Range bits 86273 86529 := scan_range (i:=256) (by decide +kernel)
private theorem p86529 : Range bits 86529 86785 := scan_range (i:=256) (by decide +kernel)
private theorem p86785 : Range bits 86785 87041 := scan_range (i:=256) (by decide +kernel)
private theorem p87041 : Range bits 87041 87297 := scan_range (i:=256) (by decide +kernel)
private theorem p87297 : Range bits 87297 87553 := scan_range (i:=256) (by decide +kernel)
private theorem p87553 : Range bits 87553 87809 := scan_range (i:=256) (by decide +kernel)
private theorem p87809 : Range bits 87809 88065 := scan_range (i:=256) (by decide +kernel)
private theorem p88065 : Range bits 88065 88321 := scan_range (i:=256) (by decide +kernel)
private theorem p88321 : Range bits 88321 88577 := scan_range (i:=256) (by decide +kernel)
private theorem p88577 : Range bits 88577 88833 := scan_range (i:=256) (by decide +kernel)
private theorem p88833 : Range bits 88833 89089 := scan_range (i:=256) (by decide +kernel)
private theorem p89089 : Range bits 89089 89345 := scan_range (i:=256) (by decide +kernel)
private theorem p89345 : Range bits 89345 89601 := scan_range (i:=256) (by decide +kernel)
private theorem p89601 : Range bits 89601 89857 := scan_range (i:=256) (by decide +kernel)
private theorem p89857 : Range bits 89857 90113 := scan_range (i:=256) (by decide +kernel)
public theorem range86017 : Range bits 86017 90113 :=
  (join (join (join (join p86017 p86273) (join p86529 p86785)) (join (join p87041 p87297) (join p87553 p87809))) (join (join (join p88065 p88321) (join p88577 p88833)) (join (join p89089 p89345) (join p89601 p89857))))
#print axioms range86017
end Sun
