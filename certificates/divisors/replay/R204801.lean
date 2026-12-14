module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p204801 : Range bits 204801 205057 := scan_range (i:=256) (by decide +kernel)
private theorem p205057 : Range bits 205057 205313 := scan_range (i:=256) (by decide +kernel)
private theorem p205313 : Range bits 205313 205569 := scan_range (i:=256) (by decide +kernel)
private theorem p205569 : Range bits 205569 205825 := scan_range (i:=256) (by decide +kernel)
private theorem p205825 : Range bits 205825 206081 := scan_range (i:=256) (by decide +kernel)
private theorem p206081 : Range bits 206081 206337 := scan_range (i:=256) (by decide +kernel)
private theorem p206337 : Range bits 206337 206593 := scan_range (i:=256) (by decide +kernel)
private theorem p206593 : Range bits 206593 206849 := scan_range (i:=256) (by decide +kernel)
private theorem p206849 : Range bits 206849 207105 := scan_range (i:=256) (by decide +kernel)
private theorem p207105 : Range bits 207105 207361 := scan_range (i:=256) (by decide +kernel)
private theorem p207361 : Range bits 207361 207617 := scan_range (i:=256) (by decide +kernel)
private theorem p207617 : Range bits 207617 207873 := scan_range (i:=256) (by decide +kernel)
private theorem p207873 : Range bits 207873 208129 := scan_range (i:=256) (by decide +kernel)
private theorem p208129 : Range bits 208129 208385 := scan_range (i:=256) (by decide +kernel)
private theorem p208385 : Range bits 208385 208641 := scan_range (i:=256) (by decide +kernel)
private theorem p208641 : Range bits 208641 208897 := scan_range (i:=256) (by decide +kernel)
public theorem range204801 : Range bits 204801 208897 :=
  (join (join (join (join p204801 p205057) (join p205313 p205569)) (join (join p205825 p206081) (join p206337 p206593))) (join (join (join p206849 p207105) (join p207361 p207617)) (join (join p207873 p208129) (join p208385 p208641))))
#print axioms range204801
end Sun
