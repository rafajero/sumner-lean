// Exact uniform-reserve search, valid for arbitrary 42-site tournaments.
// selected and available are disjoint, all remaining sites are excluded.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
using M=std::uint64_t;
const M V=(M(1)<<42)-1;
int pop(M x){return __builtin_popcountll(x);}
M first(M x){return x&-x;}
struct Solver{
 std::array<M,42> row;
 int j;
 int ways[43][6]{};
 Solver(){for(int n=0;n<=42;n++){ways[n][0]=1;for(int k=1;k<=5 && k<=n;k++)ways[n][k]=ways[n-1][k-1]+ways[n-1][k];}}
 M search(M chosen,M avail){
    int slots=2*j-pop(chosen);
    if(slots<0 || pop(avail)<slots)return 0;
    M pivot=0,neighbors=0;int need=0,best=10000000;
    for(M rest=V^chosen;rest;rest&=rest-1){
        M x=first(rest); M r=row[__builtin_ctzll(x)];
        int deficit=j-pop(r&chosen);
        if(deficit<=0)continue;
        M choices=r&avail;
        int count=pop(choices);
        int cost=(deficit>slots||deficit>count)?0:ways[count][deficit];
        if(!cost){
            if(!(x&avail)||!slots)return 0;
            return search(chosen|x,avail^x);
        }
        cost+=bool(x&avail);
        if(cost<best){best=cost;pivot=x;neighbors=choices;need=deficit;}
    }
    if(!pivot){while(slots--){M x=first(avail);chosen|=x;avail^=x;}return chosen;}
    if(avail&pivot){
        avail^=pivot;
        if(M z=search(chosen|pivot,avail))return z;
    }
    return pick(chosen,avail,neighbors,need);
 }
 M pick(M chosen,M avail,M neighbors,int need){
    if(!need)return search(chosen,avail);
    while(pop(neighbors)>=need){
        M x=first(neighbors);neighbors^=x;avail^=x;
        if(M z=pick(chosen|x,avail,neighbors,need-1))return z;
    }
    return 0;
 }
};
int main(){
 Solver s;int a,b,c,n;
 while(std::cin>>a>>b>>c>>n){
    for(M &r:s.row)if(!(std::cin>>r))return 2;
    std::cout<<a<<' '<<b<<' '<<c<<' '<<n;
    for(int sign=0;sign<2;sign++){
        for(s.j=1;s.j<=5;s.j++){
            M z=s.search(0,V);
            if(z){
                if(pop(z)!=2*s.j)return 3;
                for(int i=0;i<42;i++)if(!(z>>i&1) && pop(z&s.row[i])<s.j)return 3;
            }
            std::cout<<' '<<z;
        }
        for(int i=0;i<42;i++)s.row[i]^=V^(M(1)<<i);
    }
    std::cout<<std::endl;
 }
}
