module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p32769 : Range bits 32769 33025 := scan_range (i:=256) (by decide +kernel)
private theorem p33025 : Range bits 33025 33281 := scan_range (i:=256) (by decide +kernel)
private theorem p33281 : Range bits 33281 33537 := scan_range (i:=256) (by decide +kernel)
private theorem p33537 : Range bits 33537 33793 := scan_range (i:=256) (by decide +kernel)
private theorem p33793 : Range bits 33793 34049 := scan_range (i:=256) (by decide +kernel)
private theorem p34049 : Range bits 34049 34305 := scan_range (i:=256) (by decide +kernel)
private theorem p34305 : Range bits 34305 34561 := scan_range (i:=256) (by decide +kernel)
private theorem p34561 : Range bits 34561 34817 := scan_range (i:=256) (by decide +kernel)
private theorem p34817 : Range bits 34817 35073 := scan_range (i:=256) (by decide +kernel)
private theorem p35073 : Range bits 35073 35329 := scan_range (i:=256) (by decide +kernel)
private theorem p35329 : Range bits 35329 35585 := scan_range (i:=256) (by decide +kernel)
private theorem p35585 : Range bits 35585 35841 := scan_range (i:=256) (by decide +kernel)
private theorem p35841 : Range bits 35841 36097 := scan_range (i:=256) (by decide +kernel)
private theorem p36097 : Range bits 36097 36353 := scan_range (i:=256) (by decide +kernel)
private theorem p36353 : Range bits 36353 36609 := scan_range (i:=256) (by decide +kernel)
private theorem p36609 : Range bits 36609 36865 := scan_range (i:=256) (by decide +kernel)
public theorem range32769 : Range bits 32769 36865 :=
  (join (join (join (join p32769 p33025) (join p33281 p33537)) (join (join p33793 p34049) (join p34305 p34561))) (join (join (join p34817 p35073) (join p35329 p35585)) (join (join p35841 p36097) (join p36353 p36609))))
#print axioms range32769
end Sun
