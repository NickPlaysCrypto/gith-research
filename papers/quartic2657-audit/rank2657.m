// Stages can be run separately on a time-limited Magma host.
if not assigned stage then stage:=5; end if;
SetColumns(0); SetSeed(2657);
K<w>:=QuadraticField(5314);
v:=(186+w)/121; h:=(-74+w)/9;
d:=v-h; j:=v^2-2; e:=d*j;
E:=EllipticCurve([K!0,j+2*v*d,0,e*(2*v+d),e^2]);
if stage eq 5 then
    lo,hi:=RankBounds(E);
    assert lo eq 1 and hi eq 1;
    print "PASS RankBounds",lo,hi;
else
    S:=TwoSelmerGroup(E);
    print "SEL2",Invariants(S);
    if stage ge 6 then
        covers,maps,mSel:=TwoDescent(E : RemoveTorsion:=true);
        D:=Domain(mSel);
        n:=Ngens(D);
        assert #S eq 2*#D and #D eq 2^n;
        print "QUOTIENT",Invariants(D),"COVERS",#covers;
        if stage gt 6 then
            i:=stage-6;
            row:=[CasselsTatePairing(mSel(D.i),mSel(D.jj)):jj in [i+1..n]];
            print "STRICT UPPER ROW",i,row;
        end if;
    end if;
end if;
