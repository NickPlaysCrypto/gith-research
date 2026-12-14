module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p221185 : Range bits 221185 221441 := scan_range (i:=256) (by decide +kernel)
private theorem p221441 : Range bits 221441 221697 := scan_range (i:=256) (by decide +kernel)
private theorem p221697 : Range bits 221697 221953 := scan_range (i:=256) (by decide +kernel)
private theorem p221953 : Range bits 221953 222209 := scan_range (i:=256) (by decide +kernel)
private theorem p222209 : Range bits 222209 222465 := scan_range (i:=256) (by decide +kernel)
private theorem p222465 : Range bits 222465 222721 := scan_range (i:=256) (by decide +kernel)
private theorem p222721 : Range bits 222721 222977 := scan_range (i:=256) (by decide +kernel)
private theorem p222977 : Range bits 222977 223233 := scan_range (i:=256) (by decide +kernel)
private theorem p223233 : Range bits 223233 223489 := scan_range (i:=256) (by decide +kernel)
private theorem p223489 : Range bits 223489 223745 := scan_range (i:=256) (by decide +kernel)
private theorem p223745 : Range bits 223745 224001 := scan_range (i:=256) (by decide +kernel)
private theorem p224001 : Range bits 224001 224257 := scan_range (i:=256) (by decide +kernel)
private theorem p224257 : Range bits 224257 224513 := scan_range (i:=256) (by decide +kernel)
private theorem p224513 : Range bits 224513 224769 := scan_range (i:=256) (by decide +kernel)
private theorem p224769 : Range bits 224769 225025 := scan_range (i:=256) (by decide +kernel)
private theorem p225025 : Range bits 225025 225281 := scan_range (i:=256) (by decide +kernel)
public theorem range221185 : Range bits 221185 225281 :=
  (join (join (join (join p221185 p221441) (join p221697 p221953)) (join (join p222209 p222465) (join p222721 p222977))) (join (join (join p223233 p223489) (join p223745 p224001)) (join (join p224257 p224513) (join p224769 p225025))))
#print axioms range221185
end Sun
