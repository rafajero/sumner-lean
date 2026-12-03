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

// Enumerate chords by increasing length. A median order has both endpoint
// majorities on every interval (moving a deficient endpoint improves the order).
// When we assign (i,j), all shorter chords on [i,j] have already been assigned.
void enumerate(Host& h, const Tree& tree, int gap, int i, std::uint64_t& count) {
    const int n=static_cast<int>(h.size());
    if (gap==n) {
        if (!fits(h,tree,n-2,bit(n-1))) throw std::runtime_error("missing anchored embedding");
        ++count;
        return;
    }
    const int j=i+gap;
    const Mask after=bit(j+1)-bit(i+1);
    const Mask before=bit(j)-bit(i);
    for (int reverse=0;reverse<=1;++reverse) {
        int u=reverse?j:i, v=reverse?i:j;
        h[u] |= bit(v);
        if (2*pop(h[i]&after)>=gap && 2*pop((~h[j])&before)>=gap) {
            if (j+1==n) enumerate(h,tree,gap+1,0,count);
            else enumerate(h,tree,gap,i+1,count);
        }
        h[u] ^= bit(v);
    }
}

Tree full_tree(int d,int r,int t) {
    auto tr=extended_tree(r,t,1);
    auto edge=std::find(tr.begin(),tr.end(),Arc{7,8});
    if (edge==tr.end()) throw std::runtime_error("missing edge before the branching leaf");
    const int first=static_cast<int>(tr.size())+1;
    *edge={7,first};
    for (int i=1;i<d;++i) tr.emplace_back(first+i-1,first+i);
    tr.emplace_back(first+d-1,8);
    return tr;
}

int main() {
    std::mt19937 rng(20261203);
    int marked=0, transitive=0, complete=0;
    for (int n : {8,9}) {
        Tree sk=window(n);
        Host h(n);
        for (int i=0;i<n-1;++i) h[i]=bit(i+1);
        std::uint64_t count=0;
        enumerate(h,sk,2,0,count);
        std::cout << n << " slots: all " << count << " endpoint-majority orders have an anchored embedding.\n" << std::flush;
        auto arm=sk;
        arm.insert(arm.end(),{{0,n},{n+1,n},{n+2,n},{n,n+3}});
        int tip=n-2;
        for (int r=0;r<=3;++r) {
            const int size=2*(n+r)+2;
            if (fits(make_host(size,0,rng),arm,tip,bit(n+r-1)-1))
                throw std::runtime_error("lower-bound check");
            ++transitive;
            for (int mode=0;mode<35;++mode) {
                auto tournament=make_host(size,mode,rng);
                std::vector<int> order(size);
                for (int i=0;i<size;++i) order[i]=i;
                for (int sample=0;sample<4;++sample) {
                    if (sample) std::shuffle(order.begin(),order.end(),rng);
                    Mask marks=0;
                    for (int i=0;i<n+r;++i) marks |= bit(order[i]);
                    if (!fits(tournament,arm,tip,marks)) throw std::runtime_error("marked window");
                    ++marked;
                }
                for (int t=0;t<=3;++t) {
                    const int size_tournament=std::max(2*r+2*n+t+10,2*r+2*n+2*t+8);
                    if (!fits(make_host(size_tournament,mode,rng),full_tree(n-7,r,t)))
                        throw std::runtime_error("full tree");
                    ++complete;
                }
            }
            arm.emplace_back(tip,n+4+r);tip=n+4+r;
        }
    }
    std::cout << marked << " marked embeddings, " << transitive << " transitive obstructions and "
              << complete << " full-tree embeddings independently checked.\n";
}
