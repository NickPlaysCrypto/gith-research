from verify import *
def spans(depth):
    x=seed
    for h in range(1,depth+1):
        x=add(x)
        p=1009
        d=len(x[0]);m=np.eye(d,dtype=np.int64).reshape(1,d,d)
        ranks=[1]
        for j in range(1,4*d):
            m=np.concatenate([m@np.array(a%p,dtype=np.int64)%p for a in x]).reshape(-1,d*d)
            # collect linearly independent rows
            i=0
            for col in range(m.shape[1]):
                nz=np.flatnonzero(m[i:,col])
                if nz.size:
                    m[[i,i+nz[0]]]=m[[i+nz[0],i]]
                    m[i]=m[i]*pow(int(m[i,col]),-1,p)%p
                    m[i+1:]=(m[i+1:]-m[i+1:,col:col+1]*m[i])%p
                    i+=1
            ranks.append(i)
            if i==d*d:break
            m=m[:i].reshape(-1,d,d)
        print(h,ranks,flush=True)
if __name__=='__main__':spans(5)
