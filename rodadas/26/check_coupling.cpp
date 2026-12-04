// Direct search for injective maps, independent of the marked-neighbour argument.
#include <algorithm>
#include <array>
#include <numeric>
#include <set>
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

// Schematic order p,y,g,...,b,t,x with x->b, where t is the pinned tip.
Tree window(int n) {
    Tree arcs{{0,2},{1,2}};
    for (int i=2;i<n-2;++i) arcs.emplace_back(i,i+1);
    arcs.emplace_back(n-1,n-3);
    return arcs;
}

Tree full_tree(int d,int r,int t) {
    auto tr=extended_tree(r,t,1);
    if (d==0) return tr;
    auto edge=std::find(tr.begin(),tr.end(),Arc{7,8});
    if (edge==tr.end()) throw std::runtime_error("missing edge before the branching leaf");
    const int first=static_cast<int>(tr.size())+1;
    *edge={7,first};
    for (int i=1;i<d;++i) tr.emplace_back(first+i-1,first+i);
    tr.emplace_back(first+d-1,8);
    return tr;
}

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

// Keep the initial triple, one slot for a nonempty directed middle, and six
// final vertices. The middle has independent entry and exit ports.
struct Requirements {
    int suffix_mask=0, suffix_forward=0, cross_mask=0, cross_forward=0;
};
using Indices = std::array<std::array<int,10>,10>;

bool require_edge(int a,int b,bool cyclic,const Indices& suffix_index,Requirements& pattern) {
    if (b==3) return a==2 || (cyclic && a<2);
    if (a==3) return b==4;
    int lo=std::min(a,b), hi=std::max(a,b);
    if (hi<3) return (a<b) != (cyclic && lo==0 && hi==2);
    if (lo>=4) {
        int flag=1<<suffix_index[lo][hi];
        pattern.suffix_mask |= flag;
        if (a<b) pattern.suffix_forward |= flag;
    } else {
        int flag=1<<(6*lo+hi-4);
        pattern.cross_mask |= flag;
        if (a<b) pattern.cross_forward |= flag;
    }
    return true;
}

// Enumerate all injections with prescribed tip and with the middle on the
// path before the second junction. Read their arc requirements directly.
std::vector<Requirements> patterns(bool cyclic,const Indices& index) {
    auto tree=window(10);
    std::array<int,9> movable{};
    std::iota(movable.begin(),movable.end(),0);
    std::set<std::array<int,4>> unique;
    do {
        std::array<int,10> w{};
        std::copy_n(movable.begin(),8,w.begin());
        w[8]=9;
        w[9]=movable.back();
        if (std::find(w.begin()+2,w.begin()+7,3)==w.begin()+7) continue;
        Requirements term;
        bool fits_all=true;
        for (auto [i,j]:tree) {
            if (!require_edge(w[i],w[j],cyclic,index,term)) { fits_all=false; break; }
        }
        if (fits_all) unique.insert({term.suffix_mask,term.suffix_forward,term.cross_mask,term.cross_forward});
    } while (std::next_permutation(movable.begin(),movable.end()));
    std::vector<Requirements> terms;
    for (auto [sm,sv,cm,cv]:unique) terms.push_back({sm,sv,cm,cv});
    std::sort(terms.begin(),terms.end(),[](const auto& a,const auto& b){
        return pop(a.cross_mask)<pop(b.cross_mask);
    });
    return terms;
}

// A bit represents one of the 2^18 assignments of the arcs joining the two
// ends. Set it exactly when some literal injection from patterns() works.
void check_cross_arcs(const std::vector<Requirements>& terms,int suffix) {
    std::array<Mask,4096> covered{};
    int missing=1<<18;
    for (const auto& p:terms) {
        if ((suffix & p.suffix_mask)!=p.suffix_forward) continue;
        if (!p.cross_mask) return;
        Mask low=0;
        for (int j=0;j<64;++j)
            if ((j & (p.cross_mask & 63))==(p.cross_forward & 63)) low|=bit(j);
        for (int word=0;word<4096;++word) {
            if ((word & (p.cross_mask>>6))!=(p.cross_forward>>6)) continue;
            missing-=pop(low & ~covered[word]);
            covered[word]|=low;
        }
        if (!missing) return;
    }
    throw std::runtime_error("compressed instance with no spanning injection");
}

void check_compressed() {
    Indices index{};
    int pair_index=0;
    for (int i=4;i<10;++i) for (int j=i+1;j<10;++j) index[i][j]=pair_index++;
    auto transitive=patterns(false,index);
    auto cyclic=patterns(true,index);
    int admissible=0;
    for (int choices=0;choices<(1<<10);++choices) {
        int suffix=0,chord=0,displayed=0;
        Host rows(6);
        for (int i=0;i<6;++i) for (int j=i+1;j<6;++j) {
            bool forward=j==i+1 || (choices & (1<<chord++));
            if (forward) { rows[i]|=bit(j); suffix|=1<<index[4+i][4+j]; }
            else { rows[j]|=bit(i); ++displayed; }
        }
        if (displayed!=minimum_cost(rows)) continue;
        ++admissible;
        check_cross_arcs(transitive,suffix);
        check_cross_arcs(cyclic,suffix);
    }
    if (!admissible) throw std::runtime_error("empty collection of suffixes");
    std::cout << admissible << " median ordered suffixes; "
              << 2LL*admissible*(1<<18) << " compressed endpoint configurations checked.\n" << std::flush;
}

int main() {
    check_compressed();
    std::mt19937 rng(20261204);
    int marked=0,complete=0;
    for (int s:{0,1,2,3,4,7}) {
        int width=s+7,tip=width-2;
        Tree arm=window(width);
        arm.insert(arm.end(),{{0,width},{width+1,width},{width+2,width},{width,width+3}});
        for (int r=0;r<=3;++r) {
            auto tree=full_tree(s,r,1);
            const int n=20+s+r;
            if (static_cast<int>(tree.size())+1!=n) throw std::runtime_error("incorrect tree order");
            for (int mode=0;mode<12;++mode) {
                auto host=make_host(2*s+2*r+16,mode,rng);
                std::vector<int> vertices(host.size());
                std::iota(vertices.begin(),vertices.end(),0);
                for (int trial=0;trial<3;++trial) {
                    if (trial) std::shuffle(vertices.begin(),vertices.end(),rng);
                    Mask marks=0;
                    for (int i=0;i<s+r+7;++i) marks |= bit(vertices[i]);
                    if (!fits(host,arm,tip,marks)) throw std::runtime_error("marked arm not found");
                    ++marked;
                }
                if (!fits(make_host(2*n-15,mode,rng),tree)) throw std::runtime_error("whole tree not found");
                ++complete;
            }
            arm.emplace_back(tip,width+4+r);
            tip=width+4+r;
        }
    }
    std::cout << marked << " marked arm embeddings and " << complete
              << " full tree embeddings independently checked.\n";
}
