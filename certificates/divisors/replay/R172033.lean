module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p172033 : Range bits 172033 172289 := scan_range (i:=256) (by decide +kernel)
private theorem p172289 : Range bits 172289 172545 := scan_range (i:=256) (by decide +kernel)
private theorem p172545 : Range bits 172545 172801 := scan_range (i:=256) (by decide +kernel)
private theorem p172801 : Range bits 172801 173057 := scan_range (i:=256) (by decide +kernel)
private theorem p173057 : Range bits 173057 173313 := scan_range (i:=256) (by decide +kernel)
private theorem p173313 : Range bits 173313 173569 := scan_range (i:=256) (by decide +kernel)
private theorem p173569 : Range bits 173569 173825 := scan_range (i:=256) (by decide +kernel)
private theorem p173825 : Range bits 173825 174081 := scan_range (i:=256) (by decide +kernel)
private theorem p174081 : Range bits 174081 174337 := scan_range (i:=256) (by decide +kernel)
private theorem p174337 : Range bits 174337 174593 := scan_range (i:=256) (by decide +kernel)
private theorem p174593 : Range bits 174593 174849 := scan_range (i:=256) (by decide +kernel)
private theorem p174849 : Range bits 174849 175105 := scan_range (i:=256) (by decide +kernel)
private theorem p175105 : Range bits 175105 175361 := scan_range (i:=256) (by decide +kernel)
private theorem p175361 : Range bits 175361 175617 := scan_range (i:=256) (by decide +kernel)
private theorem p175617 : Range bits 175617 175873 := scan_range (i:=256) (by decide +kernel)
private theorem p175873 : Range bits 175873 176129 := scan_range (i:=256) (by decide +kernel)
public theorem range172033 : Range bits 172033 176129 :=
  (join (join (join (join p172033 p172289) (join p172545 p172801)) (join (join p173057 p173313) (join p173569 p173825))) (join (join (join p174081 p174337) (join p174593 p174849)) (join (join p175105 p175361) (join p175617 p175873))))
#print axioms range172033
end Sun
