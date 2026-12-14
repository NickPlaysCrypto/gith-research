module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p73729 : Range bits 73729 73985 := scan_range (i:=256) (by decide +kernel)
private theorem p73985 : Range bits 73985 74241 := scan_range (i:=256) (by decide +kernel)
private theorem p74241 : Range bits 74241 74497 := scan_range (i:=256) (by decide +kernel)
private theorem p74497 : Range bits 74497 74753 := scan_range (i:=256) (by decide +kernel)
private theorem p74753 : Range bits 74753 75009 := scan_range (i:=256) (by decide +kernel)
private theorem p75009 : Range bits 75009 75265 := scan_range (i:=256) (by decide +kernel)
private theorem p75265 : Range bits 75265 75521 := scan_range (i:=256) (by decide +kernel)
private theorem p75521 : Range bits 75521 75777 := scan_range (i:=256) (by decide +kernel)
private theorem p75777 : Range bits 75777 76033 := scan_range (i:=256) (by decide +kernel)
private theorem p76033 : Range bits 76033 76289 := scan_range (i:=256) (by decide +kernel)
private theorem p76289 : Range bits 76289 76545 := scan_range (i:=256) (by decide +kernel)
private theorem p76545 : Range bits 76545 76801 := scan_range (i:=256) (by decide +kernel)
private theorem p76801 : Range bits 76801 77057 := scan_range (i:=256) (by decide +kernel)
private theorem p77057 : Range bits 77057 77313 := scan_range (i:=256) (by decide +kernel)
private theorem p77313 : Range bits 77313 77569 := scan_range (i:=256) (by decide +kernel)
private theorem p77569 : Range bits 77569 77825 := scan_range (i:=256) (by decide +kernel)
public theorem range73729 : Range bits 73729 77825 :=
  (join (join (join (join p73729 p73985) (join p74241 p74497)) (join (join p74753 p75009) (join p75265 p75521))) (join (join (join p75777 p76033) (join p76289 p76545)) (join (join p76801 p77057) (join p77313 p77569))))
#print axioms range73729
end Sun
