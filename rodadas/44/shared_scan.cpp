// Exhaustively screen all orientations with the shared-parent inequality of round 32.
// Input per shape: n followed by its n-1 pairs of endpoints. Output: failing masks.
#include <algorithm>
#include <array>
#include <iostream>
#include <utility>
#include <vector>

constexpr int limit = 13;
struct Child { int v, edge; bool reversed; };
struct Rooting {
    int n, root;
    std::array<int,limit> order{}, parent{}, edge{};
    std::array<bool,limit> reversed{};
    Rooting(int size, int r, const std::array<std::vector<Child>,limit>& adj) : n(size),root(r) {
        order[0]=root; parent[root]=-1;
        int end=1;
        for(int i=0;i<end;++i) for(const auto& step:adj[order[i]]) {
            if(step.v==parent[order[i]]) continue;
            const int v=step.v;
            order[end++]=v; parent[v]=order[i]; edge[v]=step.edge; reversed[v]=step.reversed;
        }
    }
    bool covers(int mask, bool dual) const {
        std::array<int,limit> head{}, size{}, demand{}, owner{}, inwardChildren{};
        head[root]=root; owner.fill(-1);
        for(int j=1;j<n;++j) {
            const int v=order[j], p=parent[v];
            const bool outward=((mask>>edge[v])&1)==reversed[v];
            if(outward==dual) {
                if(p==root) return false;
                head[v]=head[p]; ++inwardChildren[p];
            } else { head[v]=v; owner[v]=p; }
        }
        for(int v=0;v<n;++v) { ++size[head[v]]; if(!inwardChildren[v]) ++demand[head[v]]; }
        int support=0, total=0;
        std::array<bool,limit> counted{};
        for(int h=0;h<n;++h) {
            if(owner[h]<0 || counted[owner[h]]) continue;
            counted[owner[h]]=true; ++support;
            int charge=0;
            for(int j=0;j<n;++j) if(owner[j]==owner[h]) {
                int later=0;
                for(int t=0;t<n;++t) if(owner[t]==owner[h] && demand[t]<demand[j]) later+=size[t];
                charge=std::max(charge,demand[j]-1-later);
            }
            total+=charge;
        }
        return 2*total+1<=support;
    }
};
int main() {
    int n,index=0;
    while(std::cin>>n) {
        if(n<2 || n>limit) return 2;
        std::array<std::vector<Child>,limit> adj;
        std::array<int,limit> incident{}, initialOut{};
        for(int e=0;e<n-1;++e) {
            int u,v; std::cin>>u>>v;
            adj[u].push_back({v,e,false}); adj[v].push_back({u,e,true});
            incident[u]|=1<<e; incident[v]|=1<<e; initialOut[u]|=1<<e;
        }
        std::vector<Rooting> roots;
        for(int u=0;u<n;++u) roots.emplace_back(n,u,adj);
        for(int mask=0;mask<(1<<(n-1));++mask) {
            bool pass=false;
            for(const auto& tree:roots) {
                const int u=tree.root, out=(initialOut[u]^mask)&incident[u];
                if((out==0 || out==incident[u]) && tree.covers(mask,out==0)) { pass=true; break; }
            }
            if(!pass) std::cout<<index<<' '<<mask<<'\n';
        }
        ++index;
    }
}
