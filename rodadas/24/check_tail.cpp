// Direct search for injective maps, independent of the marked-neighbour argument.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Host = std::vector<Mask>;
using Arc = std::pair<int,int>;
using Tree = std::vector<Arc>;

Mask bit(int x) { return Mask{1} << x; }
int pop(Mask x) { return __builtin_popcountll(x); }
int take(Mask& x) {
    int i = __builtin_ctzll(x);
    x &= x-1;
    return i;
}

bool extend_map(const Host& out, const Tree& edges, std::vector<int>& f, Mask free) {
    int pick=-1;
    Mask best=0;
    for (int i=0; i<static_cast<int>(f.size()); ++i) {
        if (f[i] >= 0) continue;
        Mask available=free;
        for (auto [u,v] : edges) {
            if (u==i && f[v]>=0) available &= ~out[f[v]];
            if (v==i && f[u]>=0) available &= out[f[u]];
        }
        if (!available) return false;
        if (pick<0 || pop(available)<pop(best)) {
            pick=i;
            best=available;
        }
    }
    if (pick<0) return true;
    while (best) {
        f[pick]=take(best);
        if (extend_map(out,edges,f,free^bit(f[pick]))) return true;
    }
    f[pick]=-1;
    return false;
}

Host make_host(int n, int mode, std::mt19937& rng) {
    Host rows(n,0);
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        bool forward = mode==0 || (mode==1 ? j-i<=n/2 : (rng()&1));
        rows[forward ? i : j] |= bit(forward ? j : i);
    }
    return rows;
}

void inspect_copy(const Host& rows, const Tree& tree, const std::vector<int>& f) {
    Mask seen=0;
    for (int x : f) {
        if (x<0 || x>=static_cast<int>(rows.size()) || (seen&bit(x)))
            throw std::runtime_error("invalid vertex assignment");
        seen |= bit(x);
    }
    for (auto [i,j] : tree)
        if (!(rows[f[i]]&bit(f[j]))) throw std::runtime_error("missing required arc");
}

// Natural order of the named tree: g,p,c,y,a,b,z,u1,u2,u3,v,w,h,
// four hub leaves, t incoming and u outgoing leaves at v, then the new leaf at u2.
Tree target(int t, int u) {
    Tree arcs{{1,0},{3,0},{1,2},{4,2},{5,2},{2,6},{0,7},{7,8},{8,9},
              {9,10},{11,10},{12,11},{13,12},{14,12},{15,12},{16,12}};
    int i=17;
    for (int k=0;k<t;++k) arcs.emplace_back(i++,10);
    for (int k=0;k<u;++k) arcs.emplace_back(10,i++);
    arcs.emplace_back(i,8);
    return arcs;
}

bool fits(const Host& h, const Tree& tr, int root=-1, Mask marks=0) {
    const Mask all=bit(h.size())-1;
    std::vector<int> f(tr.size()+1,-1);
    if (root<0) {
        if (!extend_map(h,tr,f,all)) return false;
        inspect_copy(h,tr,f);
        return true;
    }
    while (marks) {
        const int at=take(marks);
        std::fill(f.begin(),f.end(),-1);
        f[root]=at;
        if (extend_map(h,tr,f,all^bit(at))) {
            inspect_copy(h,tr,f);
            return true;
        }
    }
    return false;
}

// Minimum number of backward edges, by removing the last vertex of an order.
int minimum_cost(const Host& h) {
    std::vector<int> dp(bit(h.size()),0);
    for (Mask s=1;s<dp.size();++s) {
        int best=100;
        Mask choices=s;
        while (choices) {
            int v=take(choices);
            Mask rest=s^bit(v);
            best=std::min(best,dp[rest]+pop(h[v]&rest));
        }
        dp[s]=best;
    }
    return dp.back();
}

Tree extended_tree(int r,int t,int u) {
    auto edges=target(t,u);
    if (r==0) return edges;
    const int first=18+t+u;
    const auto old=std::find(edges.begin(),edges.end(),Arc{9,10});
    if (old==edges.end()) throw std::runtime_error("missing arc to subdivide");
    *old={9,first};
    for (int i=1;i<r;++i) edges.emplace_back(first+i-1,first+i);
    edges.emplace_back(first+r-1,10);
    return edges;
}

int main() {
    const Tree skeleton{{0,2},{1,2},{2,3},{3,4},{4,5},{6,4}};
    int medians=0,failures=0;
    for (Mask mask=0;mask<bit(15);++mask) {
        Host h(7);
        int chord=0;
        for (int i=0;i<7;++i) for (int j=i+1;j<7;++j) {
            bool forward=(j==i+1) || (mask&bit(chord++));
            h[forward?i:j] |= bit(forward?j:i);
        }
        const bool hit=fits(h,skeleton,5,bit(6));
        int cost=0;
        for (int i=0;i<7;++i) cost+=pop(h[i]&(bit(i)-1));
        if (!hit) ++failures;
        if (cost==minimum_cost(h)) {
            ++medians;
            if (!hit) throw std::runtime_error("median window with no anchored copy");
        }
        if (!mask && hit) throw std::runtime_error("backward-chord obstruction missing");
    }
    if (failures!=356 || !medians) throw std::runtime_error("unexpected window counts");
    std::mt19937 rng(20261203);
    int marked=0, negatives=0, families=0, special=0;
    Tree arm=skeleton;
    arm.insert(arm.end(),{{0,7},{8,7},{9,7},{7,10}});
    int root=5;
    for (int r=0;r<=6;++r) {
        const int n=2*r+16;
        for (int extra : {0,4,11}) {
            if (fits(make_host(n+extra,0,rng),arm,root,bit(r+6)-1))
                throw std::runtime_error("transitive obstruction failed");
            ++negatives;
        }
        for (int mode=0;mode<40;++mode) {
            auto h=make_host(n,mode,rng);
            std::vector<int> order(n);
            for (int i=0;i<n;++i) order[i]=i;
            for (int sample=0;sample<5;++sample) {
                if (sample) std::shuffle(order.begin(),order.end(),rng);
                Mask m=0;
                for (int i=0;i<r+7;++i) m|=bit(order[i]);
                if (!fits(h,arm,root,m)) throw std::runtime_error("missing marked copy");
                ++marked;
            }
        }
        for (int t=0;t<=2;++t) for (int u=0;u<=2;++u) {
            const int cutoff=u==1 ? std::max(2*r+t+24,2*r+2*t+22)
                                   : 2*r+2*t+26+std::max(0,2*u-1);
            for (int mode=0;mode<5;++mode) {
                if (!fits(make_host(cutoff,mode,rng),extended_tree(r,t,u)))
                    throw std::runtime_error("missing family copy");
                ++families;
            }
        }
        arm.emplace_back(root,11+r);
        root=11+r;
    }
    for (int mode=0;mode<130;++mode) {
        if (!fits(make_host(27,mode,rng),extended_tree(1,1,1)))
            throw std::runtime_error("21 in 27");
        ++special;
    }
    std::cout << "32768 Hamiltonian orders: " << medians << " median, all with anchored skeleton; "
              << failures << " nonmedian orders lack it.\n"
              << marked << " marked arm samples and " << negatives << " transitive obstructions (r=0..6).\n"
              << families << " variable tree samples and " << special << " additional 21-in-27 embeddings.\n";
}
