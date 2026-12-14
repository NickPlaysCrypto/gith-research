module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p57345 : Range bits 57345 57601 := scan_range (i:=256) (by decide +kernel)
private theorem p57601 : Range bits 57601 57857 := scan_range (i:=256) (by decide +kernel)
private theorem p57857 : Range bits 57857 58113 := scan_range (i:=256) (by decide +kernel)
private theorem p58113 : Range bits 58113 58369 := scan_range (i:=256) (by decide +kernel)
private theorem p58369 : Range bits 58369 58625 := scan_range (i:=256) (by decide +kernel)
private theorem p58625 : Range bits 58625 58881 := scan_range (i:=256) (by decide +kernel)
private theorem p58881 : Range bits 58881 59137 := scan_range (i:=256) (by decide +kernel)
private theorem p59137 : Range bits 59137 59393 := scan_range (i:=256) (by decide +kernel)
private theorem p59393 : Range bits 59393 59649 := scan_range (i:=256) (by decide +kernel)
private theorem p59649 : Range bits 59649 59905 := scan_range (i:=256) (by decide +kernel)
private theorem p59905 : Range bits 59905 60161 := scan_range (i:=256) (by decide +kernel)
private theorem p60161 : Range bits 60161 60417 := scan_range (i:=256) (by decide +kernel)
private theorem p60417 : Range bits 60417 60673 := scan_range (i:=256) (by decide +kernel)
private theorem p60673 : Range bits 60673 60929 := scan_range (i:=256) (by decide +kernel)
private theorem p60929 : Range bits 60929 61185 := scan_range (i:=256) (by decide +kernel)
private theorem p61185 : Range bits 61185 61441 := scan_range (i:=256) (by decide +kernel)
public theorem range57345 : Range bits 57345 61441 :=
  (join (join (join (join p57345 p57601) (join p57857 p58113)) (join (join p58369 p58625) (join p58881 p59137))) (join (join (join p59393 p59649) (join p59905 p60161)) (join (join p60417 p60673) (join p60929 p61185))))
#print axioms range57345
end Sun
