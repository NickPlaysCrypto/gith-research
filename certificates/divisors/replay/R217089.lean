module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p217089 : Range bits 217089 217345 := scan_range (i:=256) (by decide +kernel)
private theorem p217345 : Range bits 217345 217601 := scan_range (i:=256) (by decide +kernel)
private theorem p217601 : Range bits 217601 217857 := scan_range (i:=256) (by decide +kernel)
private theorem p217857 : Range bits 217857 218113 := scan_range (i:=256) (by decide +kernel)
private theorem p218113 : Range bits 218113 218369 := scan_range (i:=256) (by decide +kernel)
private theorem p218369 : Range bits 218369 218625 := scan_range (i:=256) (by decide +kernel)
private theorem p218625 : Range bits 218625 218881 := scan_range (i:=256) (by decide +kernel)
private theorem p218881 : Range bits 218881 219137 := scan_range (i:=256) (by decide +kernel)
private theorem p219137 : Range bits 219137 219393 := scan_range (i:=256) (by decide +kernel)
private theorem p219393 : Range bits 219393 219649 := scan_range (i:=256) (by decide +kernel)
private theorem p219649 : Range bits 219649 219905 := scan_range (i:=256) (by decide +kernel)
private theorem p219905 : Range bits 219905 220161 := scan_range (i:=256) (by decide +kernel)
private theorem p220161 : Range bits 220161 220417 := scan_range (i:=256) (by decide +kernel)
private theorem p220417 : Range bits 220417 220673 := scan_range (i:=256) (by decide +kernel)
private theorem p220673 : Range bits 220673 220929 := scan_range (i:=256) (by decide +kernel)
private theorem p220929 : Range bits 220929 221185 := scan_range (i:=256) (by decide +kernel)
public theorem range217089 : Range bits 217089 221185 :=
  (join (join (join (join p217089 p217345) (join p217601 p217857)) (join (join p218113 p218369) (join p218625 p218881))) (join (join (join p219137 p219393) (join p219649 p219905)) (join (join p220161 p220417) (join p220673 p220929))))
#print axioms range217089
end Sun
