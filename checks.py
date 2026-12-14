"""Recompute small numerical checks from the displayed inputs with Python 3.11+."""
from fractions import Fraction
from pathlib import Path
import json
from math import gcd

def check(ok):
    if not ok:
        raise ValueError("failed check")

def main():
    rows = json.loads((Path(__file__).parent / "studies/counts.json").read_text())
    check(len(rows) == 8)
    for row in rows:
        for name in ("first","second"):
            a,b,c,d,k = row[name]
            check(0 <= a <= b and 0 <= c <= d and k >= 0)
            # The most adverse split of a fixed number of edits is at an endpoint.
            def gap(x,y):
                return Fraction(a-x,b) - Fraction(c+y,d)
            for n in (k,k+1):
                lo, hi = max(0,n-d+c), min(a,n)
                check(lo <= hi and (min(gap(x,n-x) for x in (lo,hi)) > 0) == (n == k))
        print(row["name"],"radii",row["first"][-1],row["second"][-1])
    check(3790962**4 + 21721639**4 == 11748057**4 + 21246674**4 ==
          222829709168266388939566312177)
    patterns = [(a,b,c,d) for b in range(17) for c in range(4) for d in range(2)
                if (a := 257-16*b-81*c-256*d) >= 0]
    check(len(patterns)==37 and sorted(t for t in patterns if sum(t)<=12)==
          [(0,11,1,0),(1,0,0,1)])
    for n in range(1,7):
        for r in range(1,2**(n-1)+1):
            for s in range(1,2**(n-1)//r+1):
                for k in range(1,16):
                    q = k*2**s + 1
                    check(gcd(2,q)==1 and
                          (2**(2*r*s)*(k**(2*r)+2**(2**n-2*r*s))-(2**(2**n)+1)) % q == 0)
    # In F_5[e]/(e^4), write the e coefficients of the two linear polynomials in t.
    u,v = (1,1),(1,-1)
    def product_tag(x,y):
        return 2 if (x[0]*y[1]+x[1]*y[0]) % 5 else 4
    check(product_tag(u,u)==2 and product_tag(u,v)==4)
    def irv(profile):
        live = set("ABC")
        while len(live)>1:
            counts = {c:0 for c in live}
            for ballot,n in profile.items():
                counts[next(c for c in ballot if c in live)] += n
            # Only the elimination must be unique.
            least = min(counts.values())
            loser, = [c for c in live if counts[c]==least]
            live.remove(loser)
        return live.pop()
    check(irv(dict(ABC=6,CAB=5,BCA=4,BAC=2))=="A")
    check(irv(dict(ABC=8,CAB=5,BCA=4))=="C")
    for w,L in [(Fraction(2,3),7),(5,12)]:
        # Normalized loads and lengths in consistent units. Compare at midspan.
        reaction = Fraction(w*L,2)
        half = Fraction(L,2)
        check(reaction*half - w*half*half/2 == Fraction(w*L**2,8))
    for x in range(-5,6):
        for y in range(-5,6):
            check(x*x-y*(-y)==x*x+y*y)
    print("All finite checks passed.")

if __name__ == "__main__":
    main()
