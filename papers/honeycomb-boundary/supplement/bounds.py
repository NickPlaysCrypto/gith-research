"""Certify the row norm bound by positive definite integer matrices, no eigensolver."""
import json
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from pathlib import Path
import numpy as np
assert __debug__
getcontext().prec=100
def pd(a):
    assert np.array_equal(a,a.T)
    prev=1
    while len(a):
        pivot=a[0,0]
        assert type(pivot) is int and pivot>0, ('failed pivot',len(a),str(pivot)[:12])
        a=(a[1:,1:]*pivot-np.outer(a[1:,0],a[0,1:]))//prev
        prev=pivot
def enclose(x):
    a,b=x
    z=np.eye(len(a),dtype=object)
    for _ in range(100):
        w=a@z@a.T+b@z@b.T
        z=(w*10**135)//w[0,0]
    w=a@z@a.T+b@z@b.T
    den=10**51
    lo,hi=[Q(w[0,0]*(den+j),z[0,0]*den) for j in (-1,1)]
    pd(z)
    pd(w*lo.denominator-z*lo.numerator)
    pd(z*hi.numerator-w*hi.denominator)
    return lo,hi
def logsmall(q):
    # sum at dyadic endpoints, round down the rational terms, majorize tail
    assert 1<=q<=2
    S=2**262
    t=(q-1)/(q+1)
    n=int(t*S)
    assert n+1<=S//2
    def series(j):
        return sum(2*j**i//S**(i-1)//i for i in range(1,222,2))
    return Q(series(n),S),Q(series(n+1)+111,S)+Q(4,2**223)
def bound(g):
    if g<8:return tuple(2*u+v for u,v in zip(logsmall(Q(2)),logsmall(g/4)))
    return tuple(3*u+v for u,v in zip(logsmall(Q(2)),logsmall(g/8)))
def dec(t):
    return Decimal(t.numerator)/Decimal(t.denominator)
def check(D):
    data=json.loads(Path('rg%d.json'%D).read_text())
    b,u=[np.array([[round(Q(x)*10**58) for x in row] for row in a],dtype=object) for a in data['state']]
    z=b*0
    c=b+u
    x=(b,u)
    y=np.block([[b+c,b],[c,b]]),np.block([[c,b],[z,z]])
    l,r=enclose(x)
    a,f=enclose(y)
    lower=bound(a/r)[0]/4
    upper=bound(f/l)[1]/4
    assert upper-lower<Q(1,10**50)
    assert lower<=Q(data['history'][-1]['two'])<=upper
    assert lower<upper<ref[0]
    # Outward rounding. Gap uses both endpoints from the earlier certificate.
    S=10**54
    L=Q(int(S*lower),S)
    U=Q(int(S*upper)+1,S)
    # Treat the recorded squared tail and the rounded trial as rational data.
    w=sum(Q(t)**2 for t in data['history'][-1]['s'][D:])
    ratios=[4*(ref[0]-U)/w,4*(ref[1]-L)/w]
    print("4gap2/w",D,format(dec(ratios[0]),'.10f'),format(dec(ratios[1]),'.10f'))
    print(D,format(dec(L),'.54f'),format(dec(U),'.54f'),format(dec(ref[1]-L),'.8E'),flush=True)
    return {'D':D,'lower':str(dec(L)),'upper':str(dec(U)),'gap_at_most':str(dec(ref[1]-L)),'ratio_bounds':[str(dec(Q(int(10**12*ratios[0]),10**12))),str(dec(Q(1+int(10**12*ratios[1]),10**12)))]}
if __name__=='__main__':
    ref=list(map(Q,json.loads(Path('reference.json').read_text())['interval']))
    data=[check(d) for d in range(1,13)]
    Path('bounds.json').write_text(json.dumps(data,indent=1)+'\n')
