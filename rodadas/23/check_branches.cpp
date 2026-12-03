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

int main() {
    const Tree skeleton{{0,2},{1,2},{2,3},{3,4},{4,5},{6,4}};
    Tree arm=skeleton;
    arm.insert(arm.end(),{{0,7},{8,7},{9,7},{7,10}});
    std::mt19937 rng(20261203);
    int marked=0, full=0, families=0;
    for (Mask mask=0; mask<bit(15); ++mask) {
        Host h(7);
        int chord=0;
        for (int i=0;i<7;++i) for (int j=i+1;j<7;++j) {
            bool forward=(j==i+1) || (mask&bit(chord++));
            h[forward?i:j] |= bit(forward?j:i);
        }
        if (chord!=15 || !fits(h,skeleton)) throw std::runtime_error("seven-vertex skeleton");
    }
    for (int mode=0;mode<130;++mode) {
        const auto h=make_host(16,mode,rng);
        std::vector<int> order(16);
        for (int i=0;i<16;++i) order[i]=i;
        for (int sample=0;sample<16;++sample) {
            if (sample) std::shuffle(order.begin(),order.end(),rng);
            Mask M=0;
            for (int i=0;i<7;++i) M|=bit(order[i]);
            if (!fits(h,arm,5,M)) throw std::runtime_error("marked root missing");
            ++marked;
        }
        if (!fits(make_host(25,mode,rng),target(1,1))) throw std::runtime_error("20 in 25");
        ++full;
    }
    for (int n : {11,16,20,25}) {
        if (fits(make_host(n,0,rng),arm,5,bit(6)-1)) throw std::runtime_error("six-mark obstruction");
    }
    for (int t=0;t<=5;++t) for (int u=0;u<=3;++u) {
        const int n = u==1 ? std::max(t+24,2*t+22) : 2*t+26+std::max(0,2*u-1);
        for (int mode=0;mode<10;++mode) {
            if (!fits(make_host(n,mode,rng),target(t,u))) throw std::runtime_error("family missing");
            ++families;
        }
    }
    std::cout << "All 32768 chord orientations of a seven-vertex directed path contain the skeleton.\n"
              << "Verified " << marked << " seven-mark arm embeddings at order 16 and four six-mark obstructions.\n"
              << "Verified all 19 arcs of the 20-vertex tree in " << full << " hosts of order 25.\n"
              << "Verified " << families << " variable-leaf family instances.\n";
}
