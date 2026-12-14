module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p24577 : Range bits 24577 24833 := scan_range (i:=256) (by decide +kernel)
private theorem p24833 : Range bits 24833 25089 := scan_range (i:=256) (by decide +kernel)
private theorem p25089 : Range bits 25089 25345 := scan_range (i:=256) (by decide +kernel)
private theorem p25345 : Range bits 25345 25601 := scan_range (i:=256) (by decide +kernel)
private theorem p25601 : Range bits 25601 25857 := scan_range (i:=256) (by decide +kernel)
private theorem p25857 : Range bits 25857 26113 := scan_range (i:=256) (by decide +kernel)
private theorem p26113 : Range bits 26113 26369 := scan_range (i:=256) (by decide +kernel)
private theorem p26369 : Range bits 26369 26625 := scan_range (i:=256) (by decide +kernel)
private theorem p26625 : Range bits 26625 26881 := scan_range (i:=256) (by decide +kernel)
private theorem p26881 : Range bits 26881 27137 := scan_range (i:=256) (by decide +kernel)
private theorem p27137 : Range bits 27137 27393 := scan_range (i:=256) (by decide +kernel)
private theorem p27393 : Range bits 27393 27649 := scan_range (i:=256) (by decide +kernel)
private theorem p27649 : Range bits 27649 27905 := scan_range (i:=256) (by decide +kernel)
private theorem p27905 : Range bits 27905 28161 := scan_range (i:=256) (by decide +kernel)
private theorem p28161 : Range bits 28161 28417 := scan_range (i:=256) (by decide +kernel)
private theorem p28417 : Range bits 28417 28673 := scan_range (i:=256) (by decide +kernel)
public theorem range24577 : Range bits 24577 28673 :=
  (join (join (join (join p24577 p24833) (join p25089 p25345)) (join (join p25601 p25857) (join p26113 p26369))) (join (join (join p26625 p26881) (join p27137 p27393)) (join (join p27649 p27905) (join p28161 p28417))))
#print axioms range24577
end Sun
