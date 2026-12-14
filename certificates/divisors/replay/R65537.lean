module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p65537 : Range bits 65537 65793 := scan_range (i:=256) (by decide +kernel)
private theorem p65793 : Range bits 65793 66049 := scan_range (i:=256) (by decide +kernel)
private theorem p66049 : Range bits 66049 66305 := scan_range (i:=256) (by decide +kernel)
private theorem p66305 : Range bits 66305 66561 := scan_range (i:=256) (by decide +kernel)
private theorem p66561 : Range bits 66561 66817 := scan_range (i:=256) (by decide +kernel)
private theorem p66817 : Range bits 66817 67073 := scan_range (i:=256) (by decide +kernel)
private theorem p67073 : Range bits 67073 67329 := scan_range (i:=256) (by decide +kernel)
private theorem p67329 : Range bits 67329 67585 := scan_range (i:=256) (by decide +kernel)
private theorem p67585 : Range bits 67585 67841 := scan_range (i:=256) (by decide +kernel)
private theorem p67841 : Range bits 67841 68097 := scan_range (i:=256) (by decide +kernel)
private theorem p68097 : Range bits 68097 68353 := scan_range (i:=256) (by decide +kernel)
private theorem p68353 : Range bits 68353 68609 := scan_range (i:=256) (by decide +kernel)
private theorem p68609 : Range bits 68609 68865 := scan_range (i:=256) (by decide +kernel)
private theorem p68865 : Range bits 68865 69121 := scan_range (i:=256) (by decide +kernel)
private theorem p69121 : Range bits 69121 69377 := scan_range (i:=256) (by decide +kernel)
private theorem p69377 : Range bits 69377 69633 := scan_range (i:=256) (by decide +kernel)
public theorem range65537 : Range bits 65537 69633 :=
  (join (join (join (join p65537 p65793) (join p66049 p66305)) (join (join p66561 p66817) (join p67073 p67329))) (join (join (join p67585 p67841) (join p68097 p68353)) (join (join p68609 p68865) (join p69121 p69377))))
#print axioms range65537
end Sun
