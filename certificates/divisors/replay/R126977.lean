module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p126977 : Range bits 126977 127233 := scan_range (i:=256) (by decide +kernel)
private theorem p127233 : Range bits 127233 127489 := scan_range (i:=256) (by decide +kernel)
private theorem p127489 : Range bits 127489 127745 := scan_range (i:=256) (by decide +kernel)
private theorem p127745 : Range bits 127745 128001 := scan_range (i:=256) (by decide +kernel)
private theorem p128001 : Range bits 128001 128257 := scan_range (i:=256) (by decide +kernel)
private theorem p128257 : Range bits 128257 128513 := scan_range (i:=256) (by decide +kernel)
private theorem p128513 : Range bits 128513 128769 := scan_range (i:=256) (by decide +kernel)
private theorem p128769 : Range bits 128769 129025 := scan_range (i:=256) (by decide +kernel)
private theorem p129025 : Range bits 129025 129281 := scan_range (i:=256) (by decide +kernel)
private theorem p129281 : Range bits 129281 129537 := scan_range (i:=256) (by decide +kernel)
private theorem p129537 : Range bits 129537 129793 := scan_range (i:=256) (by decide +kernel)
private theorem p129793 : Range bits 129793 130049 := scan_range (i:=256) (by decide +kernel)
private theorem p130049 : Range bits 130049 130305 := scan_range (i:=256) (by decide +kernel)
private theorem p130305 : Range bits 130305 130561 := scan_range (i:=256) (by decide +kernel)
private theorem p130561 : Range bits 130561 130817 := scan_range (i:=256) (by decide +kernel)
private theorem p130817 : Range bits 130817 131073 := scan_range (i:=256) (by decide +kernel)
public theorem range126977 : Range bits 126977 131073 :=
  (join (join (join (join p126977 p127233) (join p127489 p127745)) (join (join p128001 p128257) (join p128513 p128769))) (join (join (join p129025 p129281) (join p129537 p129793)) (join (join p130049 p130305) (join p130561 p130817))))
#print axioms range126977
end Sun
