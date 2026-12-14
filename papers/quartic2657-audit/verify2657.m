// Run all stages by default. Set stage to 1, 2, 3 or 4 for a separate session.
if not assigned stage then stage:=0; end if;
SetColumns(0);
SetSeed(2657);
R<u> := PolynomialRing(Rationals());
A:=121*u^2-372*u+242;
B:=9*u^2+148*u+18;
C:=u^2-2;
f:=A*B*C;
assert IsPrime(2657) and 4^4+7^4 eq 2657;
assert IsSquarefree(f) and &and[IsIrreducible(g):g in [A,B,C]];
k:=Rationals()!56/65;
assert Evaluate(C,k) eq -5314/4225 and Evaluate(f,k) eq -163415230167816/75418890625;
if stage in [0,1] then
    S,delta:=TwoCoverDescent(HyperellipticCurve(f));
    assert S eq {delta(Domain(delta)!1)};
    print "PASS singleton identity descent";
end if;
K<w>:=QuadraticField(5314);
v:=(186+w)/121; h:=(-74+w)/9;
assert Evaluate(A,v) eq 0 and Evaluate(B,h) eq 0;
d:=v-h; j:=v^2-2; e:=d*j;
E<X,Y,Z>:=EllipticCurve([K!0,j+2*v*d,0,e*(2*v+d),e^2]);
P:=E![0,e]; T:=E![-j,0];
assert 2*T eq E!0 and (v*h+2)/(v+h) eq k;
if stage in [0,2] then
    S2:=TwoSelmerGroup(E);
    covers,cmaps,mSel:=TwoDescent(E : RemoveTorsion:=true);
    D:=Domain(mSel); n:=Ngens(D);
    M:=Matrix(GF(2),n,n,[i eq j select 0 else CasselsTatePairing(mSel(D.i),mSel(D.j)):i,j in [1..n]]);
    print "Selmer invariants, quotient, Cassels-Tate matrix:",Invariants(S2),Invariants(D),M;
    assert #S2 eq 2*#D and #D eq 2^n and M eq Transpose(M) and n-Rank(M) le 1;
    tors,mt:=TorsionSubgroup(E);
    assert Invariants(tors) eq [2] and mt(tors.1) eq T and P ne T and P ne E!0;
    print "PASS rank one via explicit pairing; full torsion order two";
end if;
if stage in [0,3,4] then
    flag,G,iota:=PseudoMordellWeilGroup(E);
    tors,mt:=TorsionSubgroup(E);
    assert Invariants(tors) eq [2] and Invariants(G) eq [2,0] and iota(G.1) eq T;
    assert not IsDivisibleBy(iota(G.2),2) and not IsDivisibleBy(iota(G.2)+T,2);
    pi:=map<E->ProjectiveSpace(Rationals(),1)|[v*X+e*Z,X]>; phiExt:=Extend(pi);
    for ell in (stage eq 3 select [7] else (stage eq 4 select [23] else [7,23])) do
        assert &and[Valuation(Norm(z),ell) eq 0:z in [e,Discriminant(E)]];
        N,V,I,cosets:=Chabauty(iota,pi,ell);
        imgs:=[phiExt(iota(g)):g in V];
        assert N eq 4 and #V eq 4 and I eq 2;
        assert #[t:t in imgs|t[2] eq 0] eq 2 and #[t:t in imgs|t[2] eq 1 and t[1] eq k] eq 2;
        print "PASS Chabauty",ell,N,#V,I,"finite image",k,"pseudo flag",flag;
    end for;
end if;
