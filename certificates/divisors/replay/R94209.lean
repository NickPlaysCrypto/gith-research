module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p94209 : Range bits 94209 94465 := scan_range (i:=256) (by decide +kernel)
private theorem p94465 : Range bits 94465 94721 := scan_range (i:=256) (by decide +kernel)
private theorem p94721 : Range bits 94721 94977 := scan_range (i:=256) (by decide +kernel)
private theorem p94977 : Range bits 94977 95233 := scan_range (i:=256) (by decide +kernel)
private theorem p95233 : Range bits 95233 95489 := scan_range (i:=256) (by decide +kernel)
private theorem p95489 : Range bits 95489 95745 := scan_range (i:=256) (by decide +kernel)
private theorem p95745 : Range bits 95745 96001 := scan_range (i:=256) (by decide +kernel)
private theorem p96001 : Range bits 96001 96257 := scan_range (i:=256) (by decide +kernel)
private theorem p96257 : Range bits 96257 96513 := scan_range (i:=256) (by decide +kernel)
private theorem p96513 : Range bits 96513 96769 := scan_range (i:=256) (by decide +kernel)
private theorem p96769 : Range bits 96769 97025 := scan_range (i:=256) (by decide +kernel)
private theorem p97025 : Range bits 97025 97281 := scan_range (i:=256) (by decide +kernel)
private theorem p97281 : Range bits 97281 97537 := scan_range (i:=256) (by decide +kernel)
private theorem p97537 : Range bits 97537 97793 := scan_range (i:=256) (by decide +kernel)
private theorem p97793 : Range bits 97793 98049 := scan_range (i:=256) (by decide +kernel)
private theorem p98049 : Range bits 98049 98305 := scan_range (i:=256) (by decide +kernel)
public theorem range94209 : Range bits 94209 98305 :=
  (join (join (join (join p94209 p94465) (join p94721 p94977)) (join (join p95233 p95489) (join p95745 p96001))) (join (join (join p96257 p96513) (join p96769 p97025)) (join (join p97281 p97537) (join p97793 p98049))))
#print axioms range94209
end Sun
