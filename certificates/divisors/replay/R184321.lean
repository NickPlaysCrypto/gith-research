module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p184321 : Range bits 184321 184577 := scan_range (i:=256) (by decide +kernel)
private theorem p184577 : Range bits 184577 184833 := scan_range (i:=256) (by decide +kernel)
private theorem p184833 : Range bits 184833 185089 := scan_range (i:=256) (by decide +kernel)
private theorem p185089 : Range bits 185089 185345 := scan_range (i:=256) (by decide +kernel)
private theorem p185345 : Range bits 185345 185601 := scan_range (i:=256) (by decide +kernel)
private theorem p185601 : Range bits 185601 185857 := scan_range (i:=256) (by decide +kernel)
private theorem p185857 : Range bits 185857 186113 := scan_range (i:=256) (by decide +kernel)
private theorem p186113 : Range bits 186113 186369 := scan_range (i:=256) (by decide +kernel)
private theorem p186369 : Range bits 186369 186625 := scan_range (i:=256) (by decide +kernel)
private theorem p186625 : Range bits 186625 186881 := scan_range (i:=256) (by decide +kernel)
private theorem p186881 : Range bits 186881 187137 := scan_range (i:=256) (by decide +kernel)
private theorem p187137 : Range bits 187137 187393 := scan_range (i:=256) (by decide +kernel)
private theorem p187393 : Range bits 187393 187649 := scan_range (i:=256) (by decide +kernel)
private theorem p187649 : Range bits 187649 187905 := scan_range (i:=256) (by decide +kernel)
private theorem p187905 : Range bits 187905 188161 := scan_range (i:=256) (by decide +kernel)
private theorem p188161 : Range bits 188161 188417 := scan_range (i:=256) (by decide +kernel)
public theorem range184321 : Range bits 184321 188417 :=
  (join (join (join (join p184321 p184577) (join p184833 p185089)) (join (join p185345 p185601) (join p185857 p186113))) (join (join (join p186369 p186625) (join p186881 p187137)) (join (join p187393 p187649) (join p187905 p188161))))
#print axioms range184321
end Sun
