module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p28673 : Range bits 28673 28929 := scan_range (i:=256) (by decide +kernel)
private theorem p28929 : Range bits 28929 29185 := scan_range (i:=256) (by decide +kernel)
private theorem p29185 : Range bits 29185 29441 := scan_range (i:=256) (by decide +kernel)
private theorem p29441 : Range bits 29441 29697 := scan_range (i:=256) (by decide +kernel)
private theorem p29697 : Range bits 29697 29953 := scan_range (i:=256) (by decide +kernel)
private theorem p29953 : Range bits 29953 30209 := scan_range (i:=256) (by decide +kernel)
private theorem p30209 : Range bits 30209 30465 := scan_range (i:=256) (by decide +kernel)
private theorem p30465 : Range bits 30465 30721 := scan_range (i:=256) (by decide +kernel)
private theorem p30721 : Range bits 30721 30977 := scan_range (i:=256) (by decide +kernel)
private theorem p30977 : Range bits 30977 31233 := scan_range (i:=256) (by decide +kernel)
private theorem p31233 : Range bits 31233 31489 := scan_range (i:=256) (by decide +kernel)
private theorem p31489 : Range bits 31489 31745 := scan_range (i:=256) (by decide +kernel)
private theorem p31745 : Range bits 31745 32001 := scan_range (i:=256) (by decide +kernel)
private theorem p32001 : Range bits 32001 32257 := scan_range (i:=256) (by decide +kernel)
private theorem p32257 : Range bits 32257 32513 := scan_range (i:=256) (by decide +kernel)
private theorem p32513 : Range bits 32513 32769 := scan_range (i:=256) (by decide +kernel)
public theorem range28673 : Range bits 28673 32769 :=
  (join (join (join (join p28673 p28929) (join p29185 p29441)) (join (join p29697 p29953) (join p30209 p30465))) (join (join (join p30721 p30977) (join p31233 p31489)) (join (join p31745 p32001) (join p32257 p32513))))
#print axioms range28673
end Sun
