module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p200705 : Range bits 200705 200961 := scan_range (i:=256) (by decide +kernel)
private theorem p200961 : Range bits 200961 201217 := scan_range (i:=256) (by decide +kernel)
private theorem p201217 : Range bits 201217 201473 := scan_range (i:=256) (by decide +kernel)
private theorem p201473 : Range bits 201473 201729 := scan_range (i:=256) (by decide +kernel)
private theorem p201729 : Range bits 201729 201985 := scan_range (i:=256) (by decide +kernel)
private theorem p201985 : Range bits 201985 202241 := scan_range (i:=256) (by decide +kernel)
private theorem p202241 : Range bits 202241 202497 := scan_range (i:=256) (by decide +kernel)
private theorem p202497 : Range bits 202497 202753 := scan_range (i:=256) (by decide +kernel)
private theorem p202753 : Range bits 202753 203009 := scan_range (i:=256) (by decide +kernel)
private theorem p203009 : Range bits 203009 203265 := scan_range (i:=256) (by decide +kernel)
private theorem p203265 : Range bits 203265 203521 := scan_range (i:=256) (by decide +kernel)
private theorem p203521 : Range bits 203521 203777 := scan_range (i:=256) (by decide +kernel)
private theorem p203777 : Range bits 203777 204033 := scan_range (i:=256) (by decide +kernel)
private theorem p204033 : Range bits 204033 204289 := scan_range (i:=256) (by decide +kernel)
private theorem p204289 : Range bits 204289 204545 := scan_range (i:=256) (by decide +kernel)
private theorem p204545 : Range bits 204545 204801 := scan_range (i:=256) (by decide +kernel)
public theorem range200705 : Range bits 200705 204801 :=
  (join (join (join (join p200705 p200961) (join p201217 p201473)) (join (join p201729 p201985) (join p202241 p202497))) (join (join (join p202753 p203009) (join p203265 p203521)) (join (join p203777 p204033) (join p204289 p204545))))
#print axioms range200705
end Sun
