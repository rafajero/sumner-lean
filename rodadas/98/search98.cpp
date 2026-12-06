// Exhaustive orbit enumeration. Edge indices and catalog format match R97.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include <utility>
using M=std::uint64_t;
using E=std::pair<int,int>;
std::array<M,42> rows;
std::vector<std::pair<bool,M>> catalog;
std::vector<E> edges;
void flip(E e){
    auto [x,y]=e; rows[x]^=M(1)<<y;rows[y]^=M(1)<<x;
}
bool retains_old(const std::array<int,6>& sites){
    for(auto [incoming,z]:catalog){
        bool ok=true;
        for(int x:sites){
            if(z&(M(1)<<x))continue;
            if(__builtin_popcountll((incoming?~rows[x]:rows[x])&z)<5){ok=false;break;}
        }
        if(ok)return true;
    }
    return false;
}
using Triple=std::array<int,3>;
int indexOf(int a,int b){if(a>b)std::swap(a,b);return b*(b-1)/2+a;}
int rotate(int v){return v<21?v:21+(v-20)%21;}
int id(Triple t){int k=t[2];return int(1LL*k*(k-1)*(k-2)/6)+t[1]*(t[1]-1)/2+t[0];}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 for(int b=1;b<42;b++)for(int a=0;a<b;a++)edges.emplace_back(a,b);
 int target=indexOf(4,5);
 if(std::string(argv[1])=="orbits"){
  std::vector<bool> seen(861LL*860*859/6);
  std::array<int,861> rot;
  for(int i=0;i<861;i++){auto [a,b]=edges[i];rot[i]=indexOf(rotate(a),rotate(b));}
  std::ofstream file(argv[2],std::ios::binary);
  std::array<long long,22> hist{};
  for(int k=2;k<861;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
   Triple t{i,j,k},u=t;if(seen[id(t)])continue;
   int n=0;
   do{seen[id(u)]=true;for(auto &x:u)x=rot[x];std::sort(u.begin(),u.end());++n;}while(u!=t);
   hist[n]++;std::array<short,4> record{short(i),short(j),short(k),short(n)};
   file.write(reinterpret_cast<char*>(record.data()),sizeof(record));
  }
  for(int i=1;i<=21;i++)if(hist[i])std::cout<<"orbit "<<i<<" "<<hist[i]<<"\n";
  return file?0:2;
 }
 for(auto &r:rows)if(!(std::cin>>r))return 2;
 bool s;M z;while(std::cin>>s>>z)catalog.emplace_back(s,z);
 if(catalog.size()!=319)return 2;
 if(std::string(argv[1])!="keep" && std::string(argv[1])!="invert")return 2;
 bool invert=std::string(argv[1])=="invert";
 std::ifstream file(argv[2],std::ios::binary);if(!file)return 2;
 std::array<short,4> rec;
 long long tested=0,clear=0;
 while(file.read(reinterpret_cast<char*>(rec.data()),sizeof(rec))){
  if((std::find(rec.begin(),rec.begin()+3,target)!=rec.begin()+3)!=invert)continue;
  tested+=rec[3];std::array<int,6> sites;
  for(int i=0;i<3;i++){auto e=edges[rec[i]];flip(e);sites[2*i]=e.first;sites[2*i+1]=e.second;}
  if(!retains_old(sites)){
   M Q=(1ULL<<2)|(1ULL<<5)|(1ULL<<9)|(1ULL<<20);bool ok=true;
   for(int x=0;x<42;x++)if(!(Q>>x&1)&&__builtin_popcountll(~rows[x]&Q)<2)ok=false;
   std::cout<<rec[0]<<" "<<rec[1]<<" "<<rec[2]<<" "<<rec[3]<<" "<<ok<<"\n";clear+=rec[3];
  }
  for(int i=0;i<3;i++)flip(edges[rec[i]]);
 }
 std::cerr<<"tested "<<tested<<" catalog cleared "<<clear<<"\n";
}
