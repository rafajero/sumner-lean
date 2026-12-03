// Direct search for injective maps, independent of the marked-neighbour argument.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Host = std::vector<Mask>;
using Arc = std::pair<int,int>;
using Tree = std::vector<Arc>;

Mask bit(int x) { return Mask{1} << x; }
int pop(Mask x) { return __builtin_popcount(x); }
int take(Mask& x) {
    int i = __builtin_ctz(x);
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

// Independent labelling: g,p,c,y,a,b,z,u = 0,1,2,3,4,5,6,7.
Tree branch(bool from_u, bool from_g) {
    Tree t{{1,0},{1,2},{4,2},{5,2},{2,6}};
    t.emplace_back(from_u ? 7 : 0, from_u ? 0 : 7);
    t.emplace_back(from_g ? 0 : 3, from_g ? 3 : 0);
    return t;
}

Mask bad_roots(const Host& rows, const Tree& tree) {
    int n=static_cast<int>(rows.size());
    Mask bad=0;
    for (int u=0; u<n; ++u) {
        std::vector<int> f(8,-1);
        f[7]=u;
        if (extend_map(rows,tree,f,(bit(n)-1)^bit(u))) inspect_copy(rows,tree,f);
        else bad |= bit(u);
    }
    return bad;
}

int main() {
    std::mt19937 rng(18001521);
    int tests=0, lower_tests=0, full_tests=0;
    for (int e=0; e<=1; ++e) for (int d=0; d<=1; ++d) {
        int count = d ? 3 : (e ? 2 : 5);
        Tree t=branch(e,d);
        for (int n : {14,17,21}) {
            for (int trial=0; trial<34; ++trial) {
                Host rows=make_host(n,trial,rng);
                if (pop(bad_roots(rows,t))>=count) throw std::runtime_error("mark guarantee failed");
                ++tests;
            }
            int b=count-1;
            for (int trial=0; trial<3; ++trial) {
                Host rows=make_host(n,trial,rng);
                for (int i=0; i<b; ++i) for (int j=i+1; j<n; ++j) {
                    bool forward = j>=b ? !e : (b==4 && j<3 ? (i+1)%3==j : true);
                    rows[i] &= ~bit(j); rows[j] &= ~bit(i);
                    rows[forward ? i : j] |= bit(forward ? j : i);
                }
                if (bad_roots(rows,t)!=bit(b)-1) throw std::runtime_error("wrong obstructed roots");
                ++lower_tests;
            }
        }
    }
    // 8=w, 9=v, 10=h, 11..14 enter h.
    Tree tree=branch(false,false);
    for (Arc arc : Tree{{10,8},{8,9},{7,9},{11,10},{12,10},{13,10},{14,10}}) tree.push_back(arc);
    if (tree.size()!=14) throw std::runtime_error("wrong tree");
    for (int trial=0; trial<130; ++trial) {
        Host rows=make_host(21,trial,rng);
        std::vector<int> f(15,-1);
        if (!extend_map(rows,tree,f,bit(21)-1)) throw std::runtime_error("missing 15-vertex tree");
        inspect_copy(rows,tree,f);
        ++full_tests;
    }
    std::cout << "Checked every root in " << tests << " host/orientation pairs at orders 14, 17 and 21.\n"
              << "Exact obstructed root sets confirmed in " << lower_tests << " padded extremal hosts.\n"
              << "All 14 arcs and 15 distinct vertices verified in " << full_tests << " tournaments of order 21.\n";
}
