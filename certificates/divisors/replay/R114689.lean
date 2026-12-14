module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p114689 : Range bits 114689 114945 := scan_range (i:=256) (by decide +kernel)
private theorem p114945 : Range bits 114945 115201 := scan_range (i:=256) (by decide +kernel)
private theorem p115201 : Range bits 115201 115457 := scan_range (i:=256) (by decide +kernel)
private theorem p115457 : Range bits 115457 115713 := scan_range (i:=256) (by decide +kernel)
private theorem p115713 : Range bits 115713 115969 := scan_range (i:=256) (by decide +kernel)
private theorem p115969 : Range bits 115969 116225 := scan_range (i:=256) (by decide +kernel)
private theorem p116225 : Range bits 116225 116481 := scan_range (i:=256) (by decide +kernel)
private theorem p116481 : Range bits 116481 116737 := scan_range (i:=256) (by decide +kernel)
private theorem p116737 : Range bits 116737 116993 := scan_range (i:=256) (by decide +kernel)
private theorem p116993 : Range bits 116993 117249 := scan_range (i:=256) (by decide +kernel)
private theorem p117249 : Range bits 117249 117505 := scan_range (i:=256) (by decide +kernel)
private theorem p117505 : Range bits 117505 117761 := scan_range (i:=256) (by decide +kernel)
private theorem p117761 : Range bits 117761 118017 := scan_range (i:=256) (by decide +kernel)
private theorem p118017 : Range bits 118017 118273 := scan_range (i:=256) (by decide +kernel)
private theorem p118273 : Range bits 118273 118529 := scan_range (i:=256) (by decide +kernel)
private theorem p118529 : Range bits 118529 118785 := scan_range (i:=256) (by decide +kernel)
public theorem range114689 : Range bits 114689 118785 :=
  (join (join (join (join p114689 p114945) (join p115201 p115457)) (join (join p115713 p115969) (join p116225 p116481))) (join (join (join p116737 p116993) (join p117249 p117505)) (join (join p117761 p118017) (join p118273 p118529))))
#print axioms range114689
end Sun
