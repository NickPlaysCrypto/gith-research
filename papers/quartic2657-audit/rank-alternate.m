SetColumns(0); SetSeed(257);
K<w>:=QuadraticField(5314);
v:=(186+w)/121; h:=(-74+w)/9;
d:=v-h; j:=v^2-2; e:=d*j;
E:=EllipticCurve([K!0,j+2*v*d,0,e*(2*v+d),e^2]);
if stage eq 31 then
    T:=E![-j,0];
    F:=Codomain(TwoIsogeny(T));
    S:=TwoSelmerGroup(F);
    H,tm:=TorsionSubgroup(F);
    t2:=#[t:t in H | 2*t eq H!0];
    print "DUAL 2-SELMER AND 2-TORSION",#S,t2,"RANK UPPER",Valuation(#S,2)-Valuation(t2,2);
else
    bounds,gens,sha:=MordellWeilShaInformation(E : RankOnly:=true, Silent:=false);
    assert bounds eq [1,1];
    print "PASS traced rank",bounds,sha;
end if;
