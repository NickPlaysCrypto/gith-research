module
public import Bitmap
namespace Sun
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
private theorem p135169 : Range bits 135169 135425 := scan_range (i:=256) (by decide +kernel)
private theorem p135425 : Range bits 135425 135681 := scan_range (i:=256) (by decide +kernel)
private theorem p135681 : Range bits 135681 135937 := scan_range (i:=256) (by decide +kernel)
private theorem p135937 : Range bits 135937 136193 := scan_range (i:=256) (by decide +kernel)
private theorem p136193 : Range bits 136193 136449 := scan_range (i:=256) (by decide +kernel)
private theorem p136449 : Range bits 136449 136705 := scan_range (i:=256) (by decide +kernel)
private theorem p136705 : Range bits 136705 136961 := scan_range (i:=256) (by decide +kernel)
private theorem p136961 : Range bits 136961 137217 := scan_range (i:=256) (by decide +kernel)
private theorem p137217 : Range bits 137217 137473 := scan_range (i:=256) (by decide +kernel)
private theorem p137473 : Range bits 137473 137729 := scan_range (i:=256) (by decide +kernel)
private theorem p137729 : Range bits 137729 137985 := scan_range (i:=256) (by decide +kernel)
private theorem p137985 : Range bits 137985 138241 := scan_range (i:=256) (by decide +kernel)
private theorem p138241 : Range bits 138241 138497 := scan_range (i:=256) (by decide +kernel)
private theorem p138497 : Range bits 138497 138753 := scan_range (i:=256) (by decide +kernel)
private theorem p138753 : Range bits 138753 139009 := scan_range (i:=256) (by decide +kernel)
private theorem p139009 : Range bits 139009 139265 := scan_range (i:=256) (by decide +kernel)
public theorem range135169 : Range bits 135169 139265 :=
  (join (join (join (join p135169 p135425) (join p135681 p135937)) (join (join p136193 p136449) (join p136705 p136961))) (join (join (join p137217 p137473) (join p137729 p137985)) (join (join p138241 p138497) (join p138753 p139009))))
#print axioms range135169
end Sun
