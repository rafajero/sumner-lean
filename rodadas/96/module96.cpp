// List every reserve of the requested size in a tournament with module 21..41.
#include <array>
#include <cstdint>
#include <vector>
#include <iostream>
#include <algorithm>
using M=std::uint64_t;
M bit(int x){return M(1)<<x;}
int pop(M m){return __builtin_popcountll(m);}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int j=std::stoi(argv[1]); if(j<1||j>5)return 2;
    const M S=bit(21)-1,G=S<<21,V=S|G;
    std::array<M,42> r;
    for(auto& row:r)if(!(std::cin>>row))return 2;
    for(int x=0;x<21;x++)if((r[x]&G)!=0 && (r[x]&G)!=G)return 3;
    for(int sign=0;sign<2;sign++){
        std::vector<M> sets[11][11];
        for(M u=0;u<=S;u++){
            int k=pop(u);if(k>2*j)continue;
            M g=u<<21;
            int low=k;
            for(int i=21;i<42 && low;i++)if(!(g&bit(i)))low=std::min(low,pop(r[i]&g));
            sets[k][low].push_back(g);
        }
        for(M z=0;z<=S;z++){
            int k=2*j-pop(z);if(k<0)continue;
            bool ok=true;
            for(int i=0;i<21 && ok;i++)if(!(z&bit(i)))
                ok=pop(r[i]&z)+((r[i]&G)?k:0)>=j;
            if(!ok)continue;
            for(int t=std::max(0,j-pop(r[21]&z));t<=k;t++)
                for(M g:sets[k][t])std::cout<<sign<<" "<<(z|g)<<"\n";
        }
        for(int i=0;i<42;i++)r[i]^=V^bit(i);
    }
}
