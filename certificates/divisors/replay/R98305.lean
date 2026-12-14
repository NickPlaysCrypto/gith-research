module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p98305 : Range bits 98305 98561 := scan_range (i:=256) (by decide +kernel)
private theorem p98561 : Range bits 98561 98817 := scan_range (i:=256) (by decide +kernel)
private theorem p98817 : Range bits 98817 99073 := scan_range (i:=256) (by decide +kernel)
private theorem p99073 : Range bits 99073 99329 := scan_range (i:=256) (by decide +kernel)
private theorem p99329 : Range bits 99329 99585 := scan_range (i:=256) (by decide +kernel)
private theorem p99585 : Range bits 99585 99841 := scan_range (i:=256) (by decide +kernel)
private theorem p99841 : Range bits 99841 100097 := scan_range (i:=256) (by decide +kernel)
private theorem p100097 : Range bits 100097 100353 := scan_range (i:=256) (by decide +kernel)
private theorem p100353 : Range bits 100353 100609 := scan_range (i:=256) (by decide +kernel)
private theorem p100609 : Range bits 100609 100865 := scan_range (i:=256) (by decide +kernel)
private theorem p100865 : Range bits 100865 101121 := scan_range (i:=256) (by decide +kernel)
private theorem p101121 : Range bits 101121 101377 := scan_range (i:=256) (by decide +kernel)
private theorem p101377 : Range bits 101377 101633 := scan_range (i:=256) (by decide +kernel)
private theorem p101633 : Range bits 101633 101889 := scan_range (i:=256) (by decide +kernel)
private theorem p101889 : Range bits 101889 102145 := scan_range (i:=256) (by decide +kernel)
private theorem p102145 : Range bits 102145 102401 := scan_range (i:=256) (by decide +kernel)
public theorem range98305 : Range bits 98305 102401 :=
  (join (join (join (join p98305 p98561) (join p98817 p99073)) (join (join p99329 p99585) (join p99841 p100097))) (join (join (join p100353 p100609) (join p100865 p101121)) (join (join p101377 p101633) (join p101889 p102145))))
#print axioms range98305
end Sun
