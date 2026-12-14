SetColumns(0); SetSeed(2657);
K<w>:=QuadraticField(5314);
v:=(186+w)/121; h:=(-74+w)/9;
d:=v-h; j:=v^2-2; e:=d*j;
E:=EllipticCurve([K!0,j+2*v*d,0,e*(2*v+d),e^2]);
bounds,gens,sha:=MordellWeilShaInformation(E : RankOnly:=true, Silent:=false);
assert bounds eq [1,1];
print "PASS rank trace",bounds,sha;
