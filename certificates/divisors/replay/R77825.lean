module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p77825 : Range bits 77825 78081 := scan_range (i:=256) (by decide +kernel)
private theorem p78081 : Range bits 78081 78337 := scan_range (i:=256) (by decide +kernel)
private theorem p78337 : Range bits 78337 78593 := scan_range (i:=256) (by decide +kernel)
private theorem p78593 : Range bits 78593 78849 := scan_range (i:=256) (by decide +kernel)
private theorem p78849 : Range bits 78849 79105 := scan_range (i:=256) (by decide +kernel)
private theorem p79105 : Range bits 79105 79361 := scan_range (i:=256) (by decide +kernel)
private theorem p79361 : Range bits 79361 79617 := scan_range (i:=256) (by decide +kernel)
private theorem p79617 : Range bits 79617 79873 := scan_range (i:=256) (by decide +kernel)
private theorem p79873 : Range bits 79873 80129 := scan_range (i:=256) (by decide +kernel)
private theorem p80129 : Range bits 80129 80385 := scan_range (i:=256) (by decide +kernel)
private theorem p80385 : Range bits 80385 80641 := scan_range (i:=256) (by decide +kernel)
private theorem p80641 : Range bits 80641 80897 := scan_range (i:=256) (by decide +kernel)
private theorem p80897 : Range bits 80897 81153 := scan_range (i:=256) (by decide +kernel)
private theorem p81153 : Range bits 81153 81409 := scan_range (i:=256) (by decide +kernel)
private theorem p81409 : Range bits 81409 81665 := scan_range (i:=256) (by decide +kernel)
private theorem p81665 : Range bits 81665 81921 := scan_range (i:=256) (by decide +kernel)
public theorem range77825 : Range bits 77825 81921 :=
  (join (join (join (join p77825 p78081) (join p78337 p78593)) (join (join p78849 p79105) (join p79361 p79617))) (join (join (join p79873 p80129) (join p80385 p80641)) (join (join p80897 p81153) (join p81409 p81665))))
#print axioms range77825
end Sun
