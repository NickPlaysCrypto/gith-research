module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p16385 : Range bits 16385 16641 := scan_range (i:=256) (by decide +kernel)
private theorem p16641 : Range bits 16641 16897 := scan_range (i:=256) (by decide +kernel)
private theorem p16897 : Range bits 16897 17153 := scan_range (i:=256) (by decide +kernel)
private theorem p17153 : Range bits 17153 17409 := scan_range (i:=256) (by decide +kernel)
private theorem p17409 : Range bits 17409 17665 := scan_range (i:=256) (by decide +kernel)
private theorem p17665 : Range bits 17665 17921 := scan_range (i:=256) (by decide +kernel)
private theorem p17921 : Range bits 17921 18177 := scan_range (i:=256) (by decide +kernel)
private theorem p18177 : Range bits 18177 18433 := scan_range (i:=256) (by decide +kernel)
private theorem p18433 : Range bits 18433 18689 := scan_range (i:=256) (by decide +kernel)
private theorem p18689 : Range bits 18689 18945 := scan_range (i:=256) (by decide +kernel)
private theorem p18945 : Range bits 18945 19201 := scan_range (i:=256) (by decide +kernel)
private theorem p19201 : Range bits 19201 19457 := scan_range (i:=256) (by decide +kernel)
private theorem p19457 : Range bits 19457 19713 := scan_range (i:=256) (by decide +kernel)
private theorem p19713 : Range bits 19713 19969 := scan_range (i:=256) (by decide +kernel)
private theorem p19969 : Range bits 19969 20225 := scan_range (i:=256) (by decide +kernel)
private theorem p20225 : Range bits 20225 20481 := scan_range (i:=256) (by decide +kernel)
public theorem range16385 : Range bits 16385 20481 :=
  (join (join (join (join p16385 p16641) (join p16897 p17153)) (join (join p17409 p17665) (join p17921 p18177))) (join (join (join p18433 p18689) (join p18945 p19201)) (join (join p19457 p19713) (join p19969 p20225))))
#print axioms range16385
end Sun
