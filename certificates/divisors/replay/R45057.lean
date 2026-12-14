module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p45057 : Range bits 45057 45313 := scan_range (i:=256) (by decide +kernel)
private theorem p45313 : Range bits 45313 45569 := scan_range (i:=256) (by decide +kernel)
private theorem p45569 : Range bits 45569 45825 := scan_range (i:=256) (by decide +kernel)
private theorem p45825 : Range bits 45825 46081 := scan_range (i:=256) (by decide +kernel)
private theorem p46081 : Range bits 46081 46337 := scan_range (i:=256) (by decide +kernel)
private theorem p46337 : Range bits 46337 46593 := scan_range (i:=256) (by decide +kernel)
private theorem p46593 : Range bits 46593 46849 := scan_range (i:=256) (by decide +kernel)
private theorem p46849 : Range bits 46849 47105 := scan_range (i:=256) (by decide +kernel)
private theorem p47105 : Range bits 47105 47361 := scan_range (i:=256) (by decide +kernel)
private theorem p47361 : Range bits 47361 47617 := scan_range (i:=256) (by decide +kernel)
private theorem p47617 : Range bits 47617 47873 := scan_range (i:=256) (by decide +kernel)
private theorem p47873 : Range bits 47873 48129 := scan_range (i:=256) (by decide +kernel)
private theorem p48129 : Range bits 48129 48385 := scan_range (i:=256) (by decide +kernel)
private theorem p48385 : Range bits 48385 48641 := scan_range (i:=256) (by decide +kernel)
private theorem p48641 : Range bits 48641 48897 := scan_range (i:=256) (by decide +kernel)
private theorem p48897 : Range bits 48897 49153 := scan_range (i:=256) (by decide +kernel)
public theorem range45057 : Range bits 45057 49153 :=
  (join (join (join (join p45057 p45313) (join p45569 p45825)) (join (join p46081 p46337) (join p46593 p46849))) (join (join (join p47105 p47361) (join p47617 p47873)) (join (join p48129 p48385) (join p48641 p48897))))
#print axioms range45057
end Sun
