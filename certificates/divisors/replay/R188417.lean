module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p188417 : Range bits 188417 188673 := scan_range (i:=256) (by decide +kernel)
private theorem p188673 : Range bits 188673 188929 := scan_range (i:=256) (by decide +kernel)
private theorem p188929 : Range bits 188929 189185 := scan_range (i:=256) (by decide +kernel)
private theorem p189185 : Range bits 189185 189441 := scan_range (i:=256) (by decide +kernel)
private theorem p189441 : Range bits 189441 189697 := scan_range (i:=256) (by decide +kernel)
private theorem p189697 : Range bits 189697 189953 := scan_range (i:=256) (by decide +kernel)
private theorem p189953 : Range bits 189953 190209 := scan_range (i:=256) (by decide +kernel)
private theorem p190209 : Range bits 190209 190465 := scan_range (i:=256) (by decide +kernel)
private theorem p190465 : Range bits 190465 190721 := scan_range (i:=256) (by decide +kernel)
private theorem p190721 : Range bits 190721 190977 := scan_range (i:=256) (by decide +kernel)
private theorem p190977 : Range bits 190977 191233 := scan_range (i:=256) (by decide +kernel)
private theorem p191233 : Range bits 191233 191489 := scan_range (i:=256) (by decide +kernel)
private theorem p191489 : Range bits 191489 191745 := scan_range (i:=256) (by decide +kernel)
private theorem p191745 : Range bits 191745 192001 := scan_range (i:=256) (by decide +kernel)
private theorem p192001 : Range bits 192001 192257 := scan_range (i:=256) (by decide +kernel)
private theorem p192257 : Range bits 192257 192513 := scan_range (i:=256) (by decide +kernel)
public theorem range188417 : Range bits 188417 192513 :=
  (join (join (join (join p188417 p188673) (join p188929 p189185)) (join (join p189441 p189697) (join p189953 p190209))) (join (join (join p190465 p190721) (join p190977 p191233)) (join (join p191489 p191745) (join p192001 p192257))))
#print axioms range188417
end Sun
