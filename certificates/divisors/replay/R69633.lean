module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p69633 : Range bits 69633 69889 := scan_range (i:=256) (by decide +kernel)
private theorem p69889 : Range bits 69889 70145 := scan_range (i:=256) (by decide +kernel)
private theorem p70145 : Range bits 70145 70401 := scan_range (i:=256) (by decide +kernel)
private theorem p70401 : Range bits 70401 70657 := scan_range (i:=256) (by decide +kernel)
private theorem p70657 : Range bits 70657 70913 := scan_range (i:=256) (by decide +kernel)
private theorem p70913 : Range bits 70913 71169 := scan_range (i:=256) (by decide +kernel)
private theorem p71169 : Range bits 71169 71425 := scan_range (i:=256) (by decide +kernel)
private theorem p71425 : Range bits 71425 71681 := scan_range (i:=256) (by decide +kernel)
private theorem p71681 : Range bits 71681 71937 := scan_range (i:=256) (by decide +kernel)
private theorem p71937 : Range bits 71937 72193 := scan_range (i:=256) (by decide +kernel)
private theorem p72193 : Range bits 72193 72449 := scan_range (i:=256) (by decide +kernel)
private theorem p72449 : Range bits 72449 72705 := scan_range (i:=256) (by decide +kernel)
private theorem p72705 : Range bits 72705 72961 := scan_range (i:=256) (by decide +kernel)
private theorem p72961 : Range bits 72961 73217 := scan_range (i:=256) (by decide +kernel)
private theorem p73217 : Range bits 73217 73473 := scan_range (i:=256) (by decide +kernel)
private theorem p73473 : Range bits 73473 73729 := scan_range (i:=256) (by decide +kernel)
public theorem range69633 : Range bits 69633 73729 :=
  (join (join (join (join p69633 p69889) (join p70145 p70401)) (join (join p70657 p70913) (join p71169 p71425))) (join (join (join p71681 p71937) (join p72193 p72449)) (join (join p72705 p72961) (join p73217 p73473))))
#print axioms range69633
end Sun
