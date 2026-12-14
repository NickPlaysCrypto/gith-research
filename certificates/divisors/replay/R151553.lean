module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p151553 : Range bits 151553 151809 := scan_range (i:=256) (by decide +kernel)
private theorem p151809 : Range bits 151809 152065 := scan_range (i:=256) (by decide +kernel)
private theorem p152065 : Range bits 152065 152321 := scan_range (i:=256) (by decide +kernel)
private theorem p152321 : Range bits 152321 152577 := scan_range (i:=256) (by decide +kernel)
private theorem p152577 : Range bits 152577 152833 := scan_range (i:=256) (by decide +kernel)
private theorem p152833 : Range bits 152833 153089 := scan_range (i:=256) (by decide +kernel)
private theorem p153089 : Range bits 153089 153345 := scan_range (i:=256) (by decide +kernel)
private theorem p153345 : Range bits 153345 153601 := scan_range (i:=256) (by decide +kernel)
private theorem p153601 : Range bits 153601 153857 := scan_range (i:=256) (by decide +kernel)
private theorem p153857 : Range bits 153857 154113 := scan_range (i:=256) (by decide +kernel)
private theorem p154113 : Range bits 154113 154369 := scan_range (i:=256) (by decide +kernel)
private theorem p154369 : Range bits 154369 154625 := scan_range (i:=256) (by decide +kernel)
private theorem p154625 : Range bits 154625 154881 := scan_range (i:=256) (by decide +kernel)
private theorem p154881 : Range bits 154881 155137 := scan_range (i:=256) (by decide +kernel)
private theorem p155137 : Range bits 155137 155393 := scan_range (i:=256) (by decide +kernel)
private theorem p155393 : Range bits 155393 155649 := scan_range (i:=256) (by decide +kernel)
public theorem range151553 : Range bits 151553 155649 :=
  (join (join (join (join p151553 p151809) (join p152065 p152321)) (join (join p152577 p152833) (join p153089 p153345))) (join (join (join p153601 p153857) (join p154113 p154369)) (join (join p154625 p154881) (join p155137 p155393))))
#print axioms range151553
end Sun
