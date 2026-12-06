// Exact scores for the original signed decets under simultaneous reversals.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <utility>
#include <algorithm>
using M=std::uint64_t;
using E=std::pair<int,int>;
std::array<M,42> rows;
std::vector<std::pair<bool,M>> catalog;
std::vector<E> edges;
void flip(E e){auto [x,y]=e; rows[x]^=M(1)<<y; rows[y]^=M(1)<<x;}
int survivors(const std::array<int,6>& sites,int n,int cap){
    int good=0;
    for(auto [incoming,z]:catalog){
        bool ok=true;
        for(int k=0;k<n && ok;k++){
            int x=sites[k];
            if(!(z&(M(1)<<x))) ok=__builtin_popcountll((incoming?~rows[x]:rows[x])&z)>=5;
        }
        if(ok && ++good>=cap)break;
    }
    return good;
}
int main(){
    for(auto &r:rows)if(!(std::cin>>r))return 2;
    bool s; M z;while(std::cin>>s>>z)catalog.emplace_back(s,z);
    if(catalog.size()!=319)return 2;
    for(int lim:{21,42}) for(int y=1;y<lim;y++)if(lim==21 || y>=21)
        for(int x=0;x<y;x++)edges.emplace_back(x,y);
    int best=320, triples=0;
    for(int i=0;i<861;i++){
        auto a=edges[i];flip(a);
        for(int j=i+1;j<861;j++){
            auto b=edges[j];flip(b);
            std::array<int,6> sites{a.first,a.second,b.first,b.second,0,0};
            int n=survivors(sites,4,best);
            if(n<best){best=n;std::cerr<<"pair minimum "<<n<<" "<<i<<" "<<j<<"\n";}
            if(n==0)std::cout<<"pair "<<i<<" "<<j<<"\n";
            if(j<210)for(int k=j+1;k<210;k++){
                auto c=edges[k];flip(c);sites[4]=c.first;sites[5]=c.second;
                if(!survivors(sites,6,1)){std::cout<<i<<" "<<j<<" "<<k<<"\n";triples++;}
                flip(c);
            }
            flip(b);
        }
        flip(a);
    }
    std::cerr<<"final pair minimum "<<best<<" triples clearing catalog "<<triples<<"\n";
}
