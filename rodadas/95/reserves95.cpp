// Exact uniform reserve existence by size and direction, for one homogeneous module.
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
using U=unsigned long long;
U bit(int i){return 1ULL<<i;}
int pop(U m){return __builtin_popcountll(m);}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 int except=std::stoi(argv[1]);std::array<U,42> r;
 for(auto &x:r)if(!(std::cin>>x))return 2;
 std::vector<int> small,group;
 for(int i=0;i<42;i++)((i<21||i==except)?small:group).push_back(i);
 U G=0;for(int i:group)G|=bit(i);
 bool any=false;
 for(int sign=0;sign<2;sign++){
  for(int i:small)if(i!=except && (r[i]&G)!=0&&(r[i]&G)!=G)return 3;
  int best[11][2][6];for(auto &a:best)for(auto &b:a)std::fill(b,b+6,-1);std::array<bool,6> found{};
  int shift=group.front();if(G!=((bit(group.size())-1)<<shift))return 4;
  for(U s=0;s<bit(group.size());s++){
   int k=pop(s);if(k>10)continue;
   U z=s<<shift, outside=G^z;int low=k, plus=k+1;
   while(outside){
    int i=__builtin_ctzll(outside), d=pop(r[i]&z);low=std::min(low,d);plus=std::min(plus,d+(except>=0 && (r[i]&bit(except))));outside&=outside-1;
   }
   int e=except<0?5:std::min(5,pop(r[except]&z));for(int t=0;t<=e;t++)best[k][0][t]=std::max(best[k][0][t],low);best[k][1][0]=std::max(best[k][1][0],plus);
  }
  for(U z=0;z<bit(small.size());z++){
   int c=pop(z);if(c>10)continue;
   for(int j=std::max(1,(c+1)/2);j<=5;j++){
    int k=2*j-c;
    bool picked=except>=0 && (z&bit(except));int need=(except<0||picked)?0:std::max(0,j-pop(r[except]&z));int score=best[k][picked][need];U plain=except<0?z:(z&~bit(except));
    if(found[j]||score<0||pop(r[shift]&plain)+score<j)continue;
    bool ok=true;for(int x:small)if(x!=except && !(z&bit(x)) && pop(r[x]&z)+((r[x]&G)?k:0)<j){ok=false;break;}
    if(ok){found[j]=true;any=true;std::cout<<(sign?"i":"o")<<j<<" ";}
   }
  }
  for(int i=0;i<42;i++)r[i]^=bit(42)-1-bit(i);
 }
 if(!any)std::cout<<"-";
}
