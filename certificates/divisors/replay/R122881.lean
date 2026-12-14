module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p122881 : Range bits 122881 123137 := scan_range (i:=256) (by decide +kernel)
private theorem p123137 : Range bits 123137 123393 := scan_range (i:=256) (by decide +kernel)
private theorem p123393 : Range bits 123393 123649 := scan_range (i:=256) (by decide +kernel)
private theorem p123649 : Range bits 123649 123905 := scan_range (i:=256) (by decide +kernel)
private theorem p123905 : Range bits 123905 124161 := scan_range (i:=256) (by decide +kernel)
private theorem p124161 : Range bits 124161 124417 := scan_range (i:=256) (by decide +kernel)
private theorem p124417 : Range bits 124417 124673 := scan_range (i:=256) (by decide +kernel)
private theorem p124673 : Range bits 124673 124929 := scan_range (i:=256) (by decide +kernel)
private theorem p124929 : Range bits 124929 125185 := scan_range (i:=256) (by decide +kernel)
private theorem p125185 : Range bits 125185 125441 := scan_range (i:=256) (by decide +kernel)
private theorem p125441 : Range bits 125441 125697 := scan_range (i:=256) (by decide +kernel)
private theorem p125697 : Range bits 125697 125953 := scan_range (i:=256) (by decide +kernel)
private theorem p125953 : Range bits 125953 126209 := scan_range (i:=256) (by decide +kernel)
private theorem p126209 : Range bits 126209 126465 := scan_range (i:=256) (by decide +kernel)
private theorem p126465 : Range bits 126465 126721 := scan_range (i:=256) (by decide +kernel)
private theorem p126721 : Range bits 126721 126977 := scan_range (i:=256) (by decide +kernel)
public theorem range122881 : Range bits 122881 126977 :=
  (join (join (join (join p122881 p123137) (join p123393 p123649)) (join (join p123905 p124161) (join p124417 p124673))) (join (join (join p124929 p125185) (join p125441 p125697)) (join (join p125953 p126209) (join p126465 p126721))))
#print axioms range122881
end Sun
