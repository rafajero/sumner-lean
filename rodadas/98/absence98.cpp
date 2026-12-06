// Independent exact check for the observed reserve-free candidates (one or two
// exceptional large vertices). Enumerate subsets on both sides of the module.
#include <array>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <vector>
using M=std::uint64_t;
constexpr M S=(M(1)<<21)-1,G=S<<21,V=S|G;
M bit(int i){return M(1)<<i;}
int pop(M x){return __builtin_popcountll(x);}
bool hasReserve(const std::array<M,42>& r,M exc){
    M regular=G^exc;
    std::array<int,2> x{-1,-1};int ecount=0;
    for(M m=exc;m;m&=m-1)x[ecount++]=__builtin_ctzll(m);
    const M exemplar=r[__builtin_ctzll(regular)]&S;
    for(M m=regular;m;m&=m-1)if((r[__builtin_ctzll(m)]&S)!=exemplar)throw 1;
    for(M fixed=exc;;fixed=(fixed-1)&exc){
        int best[11][6][6];for(auto &a:best)for(auto &b:a)std::fill(b,b+6,-1);
        for(M u=regular;;u=(u-1)&regular){
            M z=u|fixed;int k=pop(z);
            if(k<=10){
                int low=k;
                for(M m=regular^u;m && low;m&=m-1)
                    low=std::min(low,pop(r[__builtin_ctzll(m)]&z));
                auto score=[&](int i){return i<0 || (bit(i)&fixed)?5:std::min(5,pop(r[i]&z));};
                int& prev=best[k][score(x[0])][score(x[1])]; prev=std::max(prev,low);
            }
            if(!u)break;
        }
        for(auto &a:best)for(int t=5;t>=0;t--)for(int v=5;v>=0;v--){
            if(t<5)a[t][v]=std::max(a[t][v],a[t+1][v]);
            if(v<5)a[t][v]=std::max(a[t][v],a[t][v+1]);
        }
        for(M z=0;z<=S;z++){
            int c=pop(z);
            for(int j=std::max(1,(c+pop(fixed)+1)/2);j<=5;j++){
                int k=2*j-c;
                auto deficit=[&](int i){return i<0 || (bit(i)&fixed)?0:std::max(0,j-pop(r[i]&z));};
                int low=best[k][deficit(x[0])][deficit(x[1])];
                if(low<0 || low+pop(exemplar&z)<j)continue;
                bool ok=true;
                for(M m=S^z;m && ok;m&=m-1){
                    M row=r[__builtin_ctzll(m)];
                    ok=pop(row&(z|fixed))+((row&regular)?k-pop(fixed):0)>=j;
                }
                if(ok)return true;
            }
        }
        if(!fixed)break;
    }
    return false;
}
int main(){
    int a,b,c,n;unsigned long total=0;
    while(std::cin>>a>>b>>c>>n){
        std::array<M,42> r;for(auto &v:r)if(!(std::cin>>v))return 2;
        M exc=0;
        for(int i=0;i<21;i++){
            M g=r[i]&G;
            exc|=pop(g)<=10?g:g^G;
        }
        if(pop(exc)>2)return 3;
        for(int sign=0;sign<2;sign++){
            if(hasReserve(r,exc))return 1;
            for(int i=0;i<42;i++)r[i]^=V^bit(i);
        }
        total+=n;
    }
    std::cout<<"Independent exact absence, both signs and all sizes: "<<total<<" triples\n";
}
