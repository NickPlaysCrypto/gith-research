module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p155649 : Range bits 155649 155905 := scan_range (i:=256) (by decide +kernel)
private theorem p155905 : Range bits 155905 156161 := scan_range (i:=256) (by decide +kernel)
private theorem p156161 : Range bits 156161 156417 := scan_range (i:=256) (by decide +kernel)
private theorem p156417 : Range bits 156417 156673 := scan_range (i:=256) (by decide +kernel)
private theorem p156673 : Range bits 156673 156929 := scan_range (i:=256) (by decide +kernel)
private theorem p156929 : Range bits 156929 157185 := scan_range (i:=256) (by decide +kernel)
private theorem p157185 : Range bits 157185 157441 := scan_range (i:=256) (by decide +kernel)
private theorem p157441 : Range bits 157441 157697 := scan_range (i:=256) (by decide +kernel)
private theorem p157697 : Range bits 157697 157953 := scan_range (i:=256) (by decide +kernel)
private theorem p157953 : Range bits 157953 158209 := scan_range (i:=256) (by decide +kernel)
private theorem p158209 : Range bits 158209 158465 := scan_range (i:=256) (by decide +kernel)
private theorem p158465 : Range bits 158465 158721 := scan_range (i:=256) (by decide +kernel)
private theorem p158721 : Range bits 158721 158977 := scan_range (i:=256) (by decide +kernel)
private theorem p158977 : Range bits 158977 159233 := scan_range (i:=256) (by decide +kernel)
private theorem p159233 : Range bits 159233 159489 := scan_range (i:=256) (by decide +kernel)
private theorem p159489 : Range bits 159489 159745 := scan_range (i:=256) (by decide +kernel)
public theorem range155649 : Range bits 155649 159745 :=
  (join (join (join (join p155649 p155905) (join p156161 p156417)) (join (join p156673 p156929) (join p157185 p157441))) (join (join (join p157697 p157953) (join p158209 p158465)) (join (join p158721 p158977) (join p159233 p159489))))
#print axioms range155649
end Sun
