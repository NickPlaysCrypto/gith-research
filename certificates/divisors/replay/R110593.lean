module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p110593 : Range bits 110593 110849 := scan_range (i:=256) (by decide +kernel)
private theorem p110849 : Range bits 110849 111105 := scan_range (i:=256) (by decide +kernel)
private theorem p111105 : Range bits 111105 111361 := scan_range (i:=256) (by decide +kernel)
private theorem p111361 : Range bits 111361 111617 := scan_range (i:=256) (by decide +kernel)
private theorem p111617 : Range bits 111617 111873 := scan_range (i:=256) (by decide +kernel)
private theorem p111873 : Range bits 111873 112129 := scan_range (i:=256) (by decide +kernel)
private theorem p112129 : Range bits 112129 112385 := scan_range (i:=256) (by decide +kernel)
private theorem p112385 : Range bits 112385 112641 := scan_range (i:=256) (by decide +kernel)
private theorem p112641 : Range bits 112641 112897 := scan_range (i:=256) (by decide +kernel)
private theorem p112897 : Range bits 112897 113153 := scan_range (i:=256) (by decide +kernel)
private theorem p113153 : Range bits 113153 113409 := scan_range (i:=256) (by decide +kernel)
private theorem p113409 : Range bits 113409 113665 := scan_range (i:=256) (by decide +kernel)
private theorem p113665 : Range bits 113665 113921 := scan_range (i:=256) (by decide +kernel)
private theorem p113921 : Range bits 113921 114177 := scan_range (i:=256) (by decide +kernel)
private theorem p114177 : Range bits 114177 114433 := scan_range (i:=256) (by decide +kernel)
private theorem p114433 : Range bits 114433 114689 := scan_range (i:=256) (by decide +kernel)
public theorem range110593 : Range bits 110593 114689 :=
  (join (join (join (join p110593 p110849) (join p111105 p111361)) (join (join p111617 p111873) (join p112129 p112385))) (join (join (join p112641 p112897) (join p113153 p113409)) (join (join p113665 p113921) (join p114177 p114433))))
#print axioms range110593
end Sun
