"""Independent small-mask, modular rank, return-minimality and entropy checks."""
from itertools import product, combinations
from pathlib import Path
from math import gcd
from decimal import Decimal as Dec, getcontext
import json
import numpy as np
getcontext().prec=72
assert __debug__
def read(name):
    return [list(map(int,line.split())) for line in Path(name+'.txt').read_text().splitlines()]
def rank(a,p=1000003):
    m=np.array(a%p,dtype=np.int64)
    i=0
    for j in range(m.shape[1]):
        rest=np.nonzero(m[i:,j])[0]
        if rest.size:
            m[[i,i+rest[0]]]=m[[i+rest[0],i]]
            m[i]=m[i]*pow(int(m[i,j]),-1,p)%p
            m[i+1:]=(m[i+1:]-m[i+1:,j:j+1]*m[i])%p
            i+=1
    return i
def add(x):
    B,U=x
    z=0*B
    return (np.block([[2*B+U,B],[B+U,B]]),np.block([[B+U,B],[z,z]]))
seed=(np.array([[2]],dtype=object),np.array([[1]],dtype=object))
def word(x,s):
    v=np.eye(len(x[0]),dtype=object)
    for a in s:v=v@x[a]
    return np.trace(v)
def pair_rank(x,p=1009):
    # Modular BFS spanning the unital algebra. Reduce each proposed column.
    x=[np.array(a%p,dtype=np.int64) for a in x]
    pending=[np.eye(len(x[0]),dtype=np.int64)]
    basis={}
    while pending:
        a=pending.pop()
        v=a.ravel()
        for i,t in basis.items():
            if v[i]:v=(v-t*v[i])%p
        nz=np.flatnonzero(v)
        if not nz.size:continue
        i=nz[0]
        basis[i]=v*pow(int(v[i]),-1,p)%p
        for b in x:pending.append(a@b%p)
    return len(basis)
def direct(n,record):
    # Count horizontal dimers by enumerating matchings of the actual 2n-cycle.
    p=record[1]
    T=np.zeros((1<<n,1<<n),dtype=np.int64)
    pos=range(2*n)
    for mask in range(1<<(2*n)):
        shift=((mask<<1)&((1<<(2*n))-1))|(mask>>(2*n-1))
        if mask&shift:continue
        used=mask|shift
        a,b=[sum(((used>>(2*i+k))&1)<<i for i in range(n)) for k in (0,1)]
        T[np.ix_([s for s in range(1<<n) if not s&a],[s for s in range(1<<n) if not s&b])]+=1
    q=(T@T.T)
    assert not (q%2).any()
    u=np.array([1<<(n-i.bit_count()) for i in range(1<<n)],dtype=np.int64)
    v=u.copy()
    x=seed
    for j in range(1,7):
        v=T@v%p
        if j<=3:assert u@v%p==record[7+j]
        if j<=4 or n<=4:
            x=add(x)
            for i in range(1<<n):
                a=[(i>>k)&1 for k in range(n)]
                assert word(x,a)%p==v[i]
    w=u.copy()
    mat=[]
    for j in range(record[2]+1):
        w=(q%p)@w%p
        mat.append(w)
    assert rank(np.stack(mat,axis=1),p)==record[4]
    print("direct cylinder",n,"paired Krylov rank",record[4])
def tests():
    for name,last,p in [('modes',19,1000003),('second',14,1000033),('control',14,113)]:
        data=read(name)
        assert [r[0] for r in data]==list(range(2,last+1))
        for n,prime,b,k,r,l,d,c,*mom in data:
            assert p==prime and b-k==r and not d and c and l==r-int(p==113 and n==14)
            assert mom[0]==(16**n+1)%p
            if name!='modes':continue
            # Enumerate frequencies directly, including the mandatory root -1.
            zeros=sum(1 for size in range(n%2,n,2) for J in combinations(range(1,n),size)
                      if sum(J)%n==(0 if n%2 else n//2))
            assert zeros==2*k
            assert b==sum(2**gcd(n,j)+2**((n+sum((2*i-j)%n==0 for i in range(n)))//2)
                          for j in range(n))//(2*n)
            if n<=9:direct(n,data[n-2])
        print(name,"passed",last-1,"sizes")
    x=seed
    for m in range(1,6):
        a,b=add(x)
        z=a*0
        n=len(a)//2
        z[:n,n:]=np.eye(n,dtype=object)
        assert not (z@z).any() and np.array_equal(b,z@a)
        for k in range(1,8):
            assert np.trace(np.linalg.matrix_power(a-b,k))==2*np.trace(np.linalg.matrix_power(x[0],k))
        x=(a,b)
        assert rank(a)==2**m
        if m<=4:
            assert pair_rank(x)==4**m
            print("matrix algebra",m,4**m)
    # Exhaust all pairs of binary 2 x 2 matrices, including singular and periodic.
    # A full modular rank suffices to establish complex irreducibility.
    mats=[np.array(t,dtype=object).reshape(2,2) for t in product(range(2),repeat=4)]
    histogram={}
    for b,u in product(mats,repeat=2):
        if pair_rank((b,u))!=4:continue
        c=b+u
        a,v=add((b,u))
        f=np.block([c,b])
        E=np.eye(4,dtype=object)[:,:2]
        w=a-v
        z=E
        returns=[]
        for j in range(4):
            returns.append(f@z)
            assert np.array_equal(returns[-1],sum(np.linalg.matrix_power(b,k)@c@
                 np.linalg.matrix_power(b,j-k) for k in range(j+1)))
            z=w@z
        assert pair_rank(returns)==4
        obs=np.vstack([f@np.linalg.matrix_power(w,k) for k in range(4)])
        assert rank(np.hstack([np.linalg.matrix_power(w,k)@E for k in range(4)]))==4
        d=rank(obs)
        histogram[d]=histogram.get(d,0)+1
        if d==2:
            assert rank(c)==2
            adj=np.trace(c)*np.eye(2,dtype=object)-c
            assert not (b@adj@b).any()
    print("binary 2x2 active dimensions",histogram)
    for d in range(1,13):
        obj=json.loads(Path('rg%d.json'%d).read_text())
        a=obj['history'][-1]
        assert a['D']==d and a['m']==(32 if d<=6 else 25)
        from fractions import Fraction
        b,u=[np.array([[round(Fraction(t)*10**58) for t in row] for row in m],dtype=object) for m in obj['state']]
        assert np.trace(b+u)>0 and np.trace(b)>0 and rank(b,1009)==d
        assert pair_rank((b,u))==d*d
        err=Dec(a['gap'])
        defect=Dec(a['defect'])
        w=sum(Dec(t)**2 for t in a['s'][d:])
        assert abs(2*err/w-1)<Dec('.01') and abs(defect/w-1)<Dec('.01')
        assert abs((err-Dec(a['gap2']))*4-defect)<defect*Dec('1e-19')
        assert abs(err-w+defect/2)<Dec('.002')*err
        print("D=%2d  2gap/w=%.9f  defect/w=%.9f  residual=%s"%(d,2*err/w,defect/w,format(err-w+defect/2,'.6E')))
if __name__=='__main__':tests()
