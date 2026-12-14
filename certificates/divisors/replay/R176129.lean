module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p176129 : Range bits 176129 176385 := scan_range (i:=256) (by decide +kernel)
private theorem p176385 : Range bits 176385 176641 := scan_range (i:=256) (by decide +kernel)
private theorem p176641 : Range bits 176641 176897 := scan_range (i:=256) (by decide +kernel)
private theorem p176897 : Range bits 176897 177153 := scan_range (i:=256) (by decide +kernel)
private theorem p177153 : Range bits 177153 177409 := scan_range (i:=256) (by decide +kernel)
private theorem p177409 : Range bits 177409 177665 := scan_range (i:=256) (by decide +kernel)
private theorem p177665 : Range bits 177665 177921 := scan_range (i:=256) (by decide +kernel)
private theorem p177921 : Range bits 177921 178177 := scan_range (i:=256) (by decide +kernel)
private theorem p178177 : Range bits 178177 178433 := scan_range (i:=256) (by decide +kernel)
private theorem p178433 : Range bits 178433 178689 := scan_range (i:=256) (by decide +kernel)
private theorem p178689 : Range bits 178689 178945 := scan_range (i:=256) (by decide +kernel)
private theorem p178945 : Range bits 178945 179201 := scan_range (i:=256) (by decide +kernel)
private theorem p179201 : Range bits 179201 179457 := scan_range (i:=256) (by decide +kernel)
private theorem p179457 : Range bits 179457 179713 := scan_range (i:=256) (by decide +kernel)
private theorem p179713 : Range bits 179713 179969 := scan_range (i:=256) (by decide +kernel)
private theorem p179969 : Range bits 179969 180225 := scan_range (i:=256) (by decide +kernel)
public theorem range176129 : Range bits 176129 180225 :=
  (join (join (join (join p176129 p176385) (join p176641 p176897)) (join (join p177153 p177409) (join p177665 p177921))) (join (join (join p178177 p178433) (join p178689 p178945)) (join (join p179201 p179457) (join p179713 p179969))))
#print axioms range176129
end Sun
