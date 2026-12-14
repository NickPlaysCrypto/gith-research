"""Boundary-filter RG in arbitrary precision. No input entropy in optimization."""
import mpmath as mp, itertools as it, json, sys, functools
from pathlib import Path
mp.mp.dps=75
assert __debug__
def block(A,B,C,D):
    d=A.rows
    m=mp.matrix(2*d)
    m[:d,:d]=A;m[:d,d:]=B;m[d:,:d]=C;m[d:,d:]=D
    return m
def add(x):
    B,U=x;C=B+U
    return block(B+C,B,C,B), block(C,B,mp.zeros(B.rows),mp.zeros(B.rows))
def apply(x,y,v):
    return x[0]*v*y[0].T+x[1]*v*y[1].T
def power(x,y=None,prec=55):
    if y is None:y=x
    v=mp.matrix(x[0].rows,y[0].rows)
    for i in range(min(v.rows,v.cols)):v[i,i]=1
    for step in range(260):
        z=apply(x,y,v)
        l=z[0,0]
        assert l>0
        z/=l
        if mp.norm(z-v,mp.inf)<mp.mpf(10)**(-prec):return l,z
        v=z
    raise ArithmeticError(step)
def seed():return (mp.matrix([[2]]),mp.matrix([[1]]))
def scale(x):
    l,_=power(x)
    return tuple(a/mp.sqrt(l) for a in x)
def balanced(x,D):
    lam,R=power(x)
    _,L=power(tuple(t.T for t in x))
    # Factor the fixed metrics by Cholesky. The singular values govern the overlap.
    a=mp.cholesky(L)
    b=mp.cholesky(R)
    U,s,V=mp.svd_r(a.T*b)
    keep=min(D,len(s))
    r=mp.diag([1/mp.sqrt(si) for si in s[:keep]])
    E=b*V.T[:,:keep]*r
    F=r*U.T[:keep,:]*a.T
    assert mp.norm(F*E-mp.eye(keep),mp.inf)<mp.mpf('1e-32')
    y=tuple(F*t*E for t in x)
    return scale(y),[si/mp.norm(s) for si in s]
def fmt(t,p=23):return mp.nstr(t,p)
def ray(x):
    y=add(x)
    rr=power(x)[0]
    xy=power(x,y)[0]
    yy=power(y)[0]
    return mp.log(xy/rr)/2,mp.log(yy/rr)/4,mp.log(yy*rr/xy**2)
def run(D,steps,ref,initial=None):
    x=scale(seed()) if initial is None else initial
    out=[]
    for m in range(1,steps+1):
        y,s=balanced(add(x),D)
        x=y
        if m<=6 or m in [8,12,16,24,32,steps]:
            h,g,d=ray(x)
            row=dict(m=m,D=D,h=fmt(h,58),two=fmt(g,58),gap=fmt(ref-h),gap2=fmt(ref-g),defect=fmt(d),s=[fmt(t,25)for t in s])
            out.append(row)
            print(m,D,fmt(ref-h,7),fmt(ref-g,7),fmt(d,6),[fmt(t,5) for t in s[:12]],flush=True)
    return out,x
if __name__=='__main__':
    ref=mp.mpf(json.loads(Path('reference.json').read_text())['interval'][0])
    for opt in sys.argv[1:]:
        D,steps=map(int,opt.split(','))
        data,x=run(D,steps,ref)
        Path('rg%d.json'%D).write_text(json.dumps(dict(history=data,state=[[[fmt(v,65)for v in row] for row in a.tolist()] for a in x]),indent=1)+'\n')
