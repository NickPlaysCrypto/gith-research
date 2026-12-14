SetColumns(0); SetSeed(257);
K<w>:=QuadraticField(5314);
v:=(186+w)/121; h:=(-74+w)/9;
d:=v-h; j:=v^2-2; e:=d*j;
E:=EllipticCurve([K!0,j+2*v*d,0,e*(2*v+d),e^2]);
F:=Codomain(TwoIsogeny(E![-j,0]));
S:=TwoSelmerGroup(F); tors,mt:=TorsionSubgroup(F);
covers,maps,toCover:=TwoDescent(F : RemoveTorsion:=true);
D:=Domain(toCover);
assert Invariants(S) eq [2,2,2,2] and Invariants(D) eq [2,2,2];
assert #[t:t in tors|2*t eq tors!0] eq 2;
nonzero:=false;
for i in [1..2] do
    for k in [i+1..3] do
        value:=CasselsTatePairing(toCover(D.i),toCover(D.k));
        print "Cassels-Tate entry on dual",i,k,value;
        if value ne 0 then nonzero:=true; break; end if;
    end for;
    if nonzero then break; end if;
end for;
assert nonzero;
print "PASS rank upper one on the 2-isogenous curve";
