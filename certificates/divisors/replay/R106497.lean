module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p106497 : Range bits 106497 106753 := scan_range (i:=256) (by decide +kernel)
private theorem p106753 : Range bits 106753 107009 := scan_range (i:=256) (by decide +kernel)
private theorem p107009 : Range bits 107009 107265 := scan_range (i:=256) (by decide +kernel)
private theorem p107265 : Range bits 107265 107521 := scan_range (i:=256) (by decide +kernel)
private theorem p107521 : Range bits 107521 107777 := scan_range (i:=256) (by decide +kernel)
private theorem p107777 : Range bits 107777 108033 := scan_range (i:=256) (by decide +kernel)
private theorem p108033 : Range bits 108033 108289 := scan_range (i:=256) (by decide +kernel)
private theorem p108289 : Range bits 108289 108545 := scan_range (i:=256) (by decide +kernel)
private theorem p108545 : Range bits 108545 108801 := scan_range (i:=256) (by decide +kernel)
private theorem p108801 : Range bits 108801 109057 := scan_range (i:=256) (by decide +kernel)
private theorem p109057 : Range bits 109057 109313 := scan_range (i:=256) (by decide +kernel)
private theorem p109313 : Range bits 109313 109569 := scan_range (i:=256) (by decide +kernel)
private theorem p109569 : Range bits 109569 109825 := scan_range (i:=256) (by decide +kernel)
private theorem p109825 : Range bits 109825 110081 := scan_range (i:=256) (by decide +kernel)
private theorem p110081 : Range bits 110081 110337 := scan_range (i:=256) (by decide +kernel)
private theorem p110337 : Range bits 110337 110593 := scan_range (i:=256) (by decide +kernel)
public theorem range106497 : Range bits 106497 110593 :=
  (join (join (join (join p106497 p106753) (join p107009 p107265)) (join (join p107521 p107777) (join p108033 p108289))) (join (join (join p108545 p108801) (join p109057 p109313)) (join (join p109569 p109825) (join p110081 p110337))))
#print axioms range106497
end Sun
