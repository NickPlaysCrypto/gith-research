module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p61441 : Range bits 61441 61697 := scan_range (i:=256) (by decide +kernel)
private theorem p61697 : Range bits 61697 61953 := scan_range (i:=256) (by decide +kernel)
private theorem p61953 : Range bits 61953 62209 := scan_range (i:=256) (by decide +kernel)
private theorem p62209 : Range bits 62209 62465 := scan_range (i:=256) (by decide +kernel)
private theorem p62465 : Range bits 62465 62721 := scan_range (i:=256) (by decide +kernel)
private theorem p62721 : Range bits 62721 62977 := scan_range (i:=256) (by decide +kernel)
private theorem p62977 : Range bits 62977 63233 := scan_range (i:=256) (by decide +kernel)
private theorem p63233 : Range bits 63233 63489 := scan_range (i:=256) (by decide +kernel)
private theorem p63489 : Range bits 63489 63745 := scan_range (i:=256) (by decide +kernel)
private theorem p63745 : Range bits 63745 64001 := scan_range (i:=256) (by decide +kernel)
private theorem p64001 : Range bits 64001 64257 := scan_range (i:=256) (by decide +kernel)
private theorem p64257 : Range bits 64257 64513 := scan_range (i:=256) (by decide +kernel)
private theorem p64513 : Range bits 64513 64769 := scan_range (i:=256) (by decide +kernel)
private theorem p64769 : Range bits 64769 65025 := scan_range (i:=256) (by decide +kernel)
private theorem p65025 : Range bits 65025 65281 := scan_range (i:=256) (by decide +kernel)
private theorem p65281 : Range bits 65281 65537 := scan_range (i:=256) (by decide +kernel)
public theorem range61441 : Range bits 61441 65537 :=
  (join (join (join (join p61441 p61697) (join p61953 p62209)) (join (join p62465 p62721) (join p62977 p63233))) (join (join (join p63489 p63745) (join p64001 p64257)) (join (join p64513 p64769) (join p65025 p65281))))
#print axioms range61441
end Sun
