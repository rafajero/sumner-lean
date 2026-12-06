// Enumerate extensions of the R98 triple-orbit representatives.
// Intersect the exact critical-edge sets of reserves surviving the triple.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <set>
#include <vector>
using U=uint64_t;
using Quad=std::array<int,4>;
constexpr int N=42,E=861,W=14;
using Mask=std::array<U,W>;
struct Reserve { U z; bool in; Mask base{}; std::array<U,N> supporters{}; };
U rows[N],initial[N];
int edge[N][N],lo[E],hi[E],rot[21][E];
std::vector<Reserve> zs;
int pop(U m){return __builtin_popcountll(m);}
int bit(U m){return __builtin_ctzll(m);}
void flip(int e){rows[lo[e]]^=1ULL<<hi[e];rows[hi[e]]^=1ULL<<lo[e];}
void toggle(Mask &m,int x,U ys){
 while(ys){int e=edge[x][bit(ys)];m[e/64]^=1ULL<<(e%64);ys&=ys-1;}
}
Quad rotated(const Quad &q,int i){
 Quad t;for(int k=0;k<4;k++)t[k]=rot[i][q[k]];
 std::sort(t.begin(),t.end());return t;
}
int triplekey(int a,int b,int c){return int(1LL*c*(c-1)*(c-2)/6)+b*(b-1)/2+a;}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 for(int x=0;x<N;x++){std::cin>>rows[x];initial[x]=rows[x];}
 int n=0;
 for(int y=1;y<N;y++)for(int x=0;x<y;x++,n++){edge[x][y]=edge[y][x]=n;lo[n]=x;hi[n]=y;}
 for(int i=0;i<21;i++)for(int e=0;e<E;e++){
  auto r=[i](int x){return x<21?x:21+(x-21+i)%21;};
  rot[i][e]=edge[r(lo[e])][r(hi[e])];
 }
 int inc;U z;
 while(std::cin>>inc>>z){
  Reserve s{};s.z=z;s.in=inc;
  for(int x=0;x<N;x++)if(!(z>>x&1)){
   U ys=(inc?~rows[x]:rows[x])&z;
   assert(pop(ys)>=5);s.supporters[x]=ys;
   if(pop(ys)==5)toggle(s.base,x,ys);
  }
  zs.push_back(s);
 }
 assert(zs.size()==319);
 std::shuffle(zs.begin(),zs.end(),std::mt19937(101));
 std::vector<bool> cleared(106009190);
 std::ifstream old(argv[2]);int a,b,c,weight,qflag;
 while(old>>a>>b>>c>>weight>>qflag){
  for(int i=0;i<21;i++){std::array<int,3> t{rot[i][a],rot[i][b],rot[i][c]};std::sort(t.begin(),t.end());cleared[triplekey(t[0],t[1],t[2])]=true;}
 }
 assert(std::count(cleared.begin(),cleared.end(),true)==40055);
 std::set<Quad> answers;
 std::ifstream file(argv[1],std::ios::binary);assert(file);
 std::array<short,4> rec;long long triples=0,total=0;
 while(file.read(reinterpret_cast<char*>(rec.data()),sizeof(rec))){
  triples+=rec[3];
  if(cleared[triplekey(rec[0],rec[1],rec[2])])continue;
  U affected=0;
  for(int k=0;k<3;k++){int e=rec[k];flip(e);affected|=(1ULL<<lo[e])|(1ULL<<hi[e]);}
  Mask allowed;allowed.fill(~U(0));allowed.back()=(1ULL<<(E%64))-1;
  for(int k=0;k<3;k++)allowed[rec[k]/64]&=~(1ULL<<(rec[k]%64));
  for(const Reserve &s:zs){
   U touched=affected&~s.z;
   int xs[6],size=0;U diff[6];bool survives=true;
   while(touched){
    int x=bit(touched);touched&=touched-1;
    if(!((rows[x]^initial[x])&s.z))continue;
    U before=s.supporters[x],after=(s.in?~rows[x]:rows[x])&s.z;
    int count=pop(after);
    if(count<5){survives=false;break;}
    U delta=(pop(before)==5?before:0)^(count==5?after:0);
    if(delta){xs[size]=x;diff[size++]=delta;}
   }
   if(!survives)continue;
   Mask crit=s.base;
   for(int k=0;k<size;k++)toggle(crit,xs[k],diff[k]);
   U any=0;for(int j=0;j<W;j++){allowed[j]&=crit[j];any|=allowed[j];}
   if(!any)break;
  }
  for(int j=0;j<W;j++)for(U m=allowed[j];m;m&=m-1){
   Quad t{rec[0],rec[1],rec[2],64*j+bit(m)};std::sort(t.begin(),t.end());
   bool ok=true;for(int skip=0;skip<4;skip++){
    int v[3],k=0;for(int h=0;h<4;h++)if(h!=skip)v[k++]=t[h];
    if(cleared[triplekey(v[0],v[1],v[2])])ok=false;
   }
   if(ok){
    // A failed reserve at the triple can also be restored by the fourth.
    int last=64*j+bit(m);flip(last);
    for(const auto &s:zs){
     U outside=(affected|(1ULL<<lo[last])|(1ULL<<hi[last]))&~s.z;bool live=true;
     while(outside){int x=bit(outside);outside&=outside-1;
      if(pop((s.in?~rows[x]:rows[x])&s.z)<5){live=false;break;}}
     if(live){ok=false;break;}
    }
    flip(last);
    if(ok){Quad key=t;for(int i=1;i<21;i++)key=std::min(key,rotated(t,i));answers.insert(key);total+=rec[3];}
   }
  }
  for(int k=0;k<3;k++)flip(rec[k]);
 }
 assert(triples==106009190);
 long long weighted=0;
 for(auto t:answers){std::set<Quad> orbit;for(int i=0;i<21;i++)orbit.insert(rotated(t,i));
  weighted+=orbit.size();for(int e:t)std::cout<<e<<" ";std::cout<<orbit.size()<<"\n";}
 assert(total==4*weighted);
 std::cerr<<"quadruples "<<weighted<<" orbits "<<answers.size()<<" marked predecessors "<<total<<"\n";
}
