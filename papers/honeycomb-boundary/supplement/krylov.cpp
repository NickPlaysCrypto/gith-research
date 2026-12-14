// C++17. One-column transfer factored through subset sums and cycle matchings.
// All arithmetic is integer. p is small enough that accumulated sums fit in int64.
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
#include <cassert>
using namespace std;
using I=int64_t;
using V=vector<I>;
using Lists=vector<vector<int>>;
I p=1000003;
I mod(I x){ x%=p;return x<0?x+p:x;}
I inv(I a){assert(a%p);I r=1;for(I n=p-2;n;n>>=1,a=a*a%p)if(n&1)r=r*a%p;return r;}
V bm(const V& seq){
    V f{1},b{1};int L=0,gap=1;I prev=1;
    for(int j=0;j<(int)seq.size();++j){
        I d=seq[j];for(int k=1;k<=L;k++) d+=seq[j-k]*f[k];
        d%=p;if(!d){gap++;continue;}
        V old=f;I c=d*inv(prev)%p;
        f.resize(max(f.size(),b.size()+gap),0);
        for(size_t k=0;k<b.size();k++) f[k+gap]=mod(f[k+gap]-c*b[k]);
        if(2*L<=j){L=j+1-L;b=old;prev=d;gap=1;}else gap++;
    }
    f.resize(L+1);return f;
}
V gcdpoly(V a,V b){
    auto trim=[](V&v){while(v.size()&&!v.back())v.pop_back();};
    trim(a);trim(b);
    while(!b.empty()){
        I c=inv(b.back());
        while(a.size()>=b.size()){
            I k=c*a.back()%p;
            for(size_t j=0;j<b.size();j++)a[a.size()-b.size()+j]=mod(a[a.size()-b.size()+j]-k*b[j]);
            trim(a);
        }
        swap(a,b);
    }
    return a;
}
int phi(int n){int r=0;for(int a=1;a<=n;a++){int x=a,y=n;while(y){int z=x%y;x=y;y=z;}r+=x==1;}return r;}
void run(int n){
    assert(n>=2&&n<=20);
    const int N=1<<n,mask=N-1;
    auto rot=[&](int r){return ((r<<1)&mask)|(r>>(n-1));};
    auto bits=[](int u){return __builtin_popcount((unsigned)u);};
    vector<int> id(N,-1),rep,size;
    for(int s=0;s<N;s++){
        if(id[s]>=0)continue;
        int k=rep.size();rep.push_back(s);size.push_back(0);
        int r=0;for(int i=0;i<n;i++)r|=((s>>i)&1)<<(n-i-1);
        for(int i=0,t=s;i<n;i++,t=rot(t),r=rot(r)){
            for(int u:{t,r})if(id[u]<0){id[u]=k;size[k]++;}
        }
    }
    int d=rep.size();
    Lists down(d),up(d),K(d);V x(d),v(d),y(d),q(d),u(d);
    vector<int> flip(d),level(d);
    for(int i=0;i<d;i++){
        int s=rep[i];
        level[i]=bits(s);flip[i]=id[mask^s];
        for(int j=0;j<n;j++) ((s>>j)&1 ?down:up)[i].push_back(id[s^(1<<j)]);
        for(int a=s;;a=(a-1)&s){
            int b=rot(a);
            if(!(b&(a^s))) K[i].push_back(id[b|(a^s)]);
            if(!a)break;
        }
        x[i]=u[i]=(I(1)<<(n-level[i]))%p;
    }
    V iv(n+1);for(int j=1;j<=n;j++)iv[j]=inv(j);
    auto zeta=[&](Lists& neighbors,bool lower){
        q=x;
        for(int j=1;j<=n;j++){
            for(int i=0;i<d;i++){
                if((lower?level[i]:n-level[i])<j){v[i]=0;continue;}
                I t=0;for(int a:neighbors[i])t+=q[a];
                v[i]=t*iv[j]%p;
                x[i]+=v[i];if(x[i]>=p)x[i]-=p;
            }
            q.swap(v);
        }
    };
    auto step=[&](){
        for(int i=0;i<d;i++)y[i]=x[flip[i]];
        x.swap(y);
        zeta(up,false);
        for(int i=0;i<d;i++){
            I z=0;for(int k:K[i])z+=x[k];
            y[i]=z%p;
        }
        x.swap(y);
        zeta(down,true);
        for(int i=0;i<d;i++)y[i]=x[flip[i]];
        x.swap(y);
    };
    I a=0;for(int j=1;j<=n;j+=2)if(!(n%j))a+=I(phi(j))<<(n/j);
    assert((a-2*n*phi(n))%(8*n)==0);
    int nullity=(a-2*n*phi(n))/(8*n),r=d-nullity;
#ifdef PAIRED_CHECK
    // Check a reduced fraction for shifted PAIR moments. Only polynomial
    // coprimality and congruence are used as the lower-bound certificate.
    V pairseq;
    for(int j=0;j<2*r+8;j++){
        step(); step();
        I val=0; for(int i=0;i<d;i++)val+=size[i]*x[i]*u[i];
        pairseq.push_back(val%p);
    }
    V denom=bm(pairseq);
    assert((int)denom.size()==r+1 && denom[0]==1 && denom[r]!=0);
    V num;
    for(int j=0;j<(int)pairseq.size();j++){
        I c=0;
        for(int k=0;k<=min(r,j);k++)c+=denom[k]*pairseq[j-k];
        if(j<r)num.push_back(c%p);else assert(c%p==0);
    }
    auto divisor=gcdpoly(num,denom);
    assert(divisor.size()==1 && divisor[0]!=0);
    cout<<n<<" "<<p<<" "<<r<<" "<<num[0]<<" "<<num.back()<<" "<<denom.back()<<" "<<divisor[0]<<endl;
    return;
#endif
    V seq;
    for(int j=0;j<2*r+8;j++){
        step();
        I val=0;for(int i=0;i<d;i++)val+=size[i]*x[i]*u[i];
        seq.push_back(val%p);
    }
    auto f=bm(seq),g=f;
    for(size_t j=1;j<g.size();j+=2)g[j]=mod(-g[j]);
    auto common=gcdpoly(f,g);
    cout<<n<<" "<<p<<" "<<d<<" "<<nullity<<" "<<r<<" "<<f.size()-1<<" "<<common.size()-1<<" "<<f.back()<<" "<<seq[0]<<" "<<seq[1]<<" "<<seq[2]<<endl;
}
int main(int argc,char**argv){
    if(argc>3)p=stoll(argv[3]);
    assert(argc>=3&&p>100&&p<=1000033);
    for(int i=2;i*i<=p;i++)assert(p%i);
    for(int n=stoi(argv[1]);n<=stoi(argv[2]);n++)run(n);
}
