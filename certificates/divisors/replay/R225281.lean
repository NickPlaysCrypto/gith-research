module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p225281 : Range bits 225281 225537 := scan_range (i:=256) (by decide +kernel)
private theorem p225537 : Range bits 225537 225793 := scan_range (i:=256) (by decide +kernel)
private theorem p225793 : Range bits 225793 226049 := scan_range (i:=256) (by decide +kernel)
private theorem p226049 : Range bits 226049 226305 := scan_range (i:=256) (by decide +kernel)
private theorem p226305 : Range bits 226305 226561 := scan_range (i:=256) (by decide +kernel)
private theorem p226561 : Range bits 226561 226817 := scan_range (i:=256) (by decide +kernel)
private theorem p226817 : Range bits 226817 227073 := scan_range (i:=256) (by decide +kernel)
private theorem p227073 : Range bits 227073 227329 := scan_range (i:=256) (by decide +kernel)
private theorem p227329 : Range bits 227329 227585 := scan_range (i:=256) (by decide +kernel)
private theorem p227585 : Range bits 227585 227841 := scan_range (i:=256) (by decide +kernel)
private theorem p227841 : Range bits 227841 228097 := scan_range (i:=256) (by decide +kernel)
private theorem p228097 : Range bits 228097 228353 := scan_range (i:=256) (by decide +kernel)
private theorem p228353 : Range bits 228353 228609 := scan_range (i:=256) (by decide +kernel)
private theorem p228609 : Range bits 228609 228865 := scan_range (i:=256) (by decide +kernel)
private theorem p228865 : Range bits 228865 229121 := scan_range (i:=256) (by decide +kernel)
private theorem p229121 : Range bits 229121 229377 := scan_range (i:=256) (by decide +kernel)
public theorem range225281 : Range bits 225281 229377 :=
  (join (join (join (join p225281 p225537) (join p225793 p226049)) (join (join p226305 p226561) (join p226817 p227073))) (join (join (join p227329 p227585) (join p227841 p228097)) (join (join p228353 p228609) (join p228865 p229121))))
#print axioms range225281
end Sun
