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

// Search backwards from the endpoint. The two unused predecessors at g
// must be distinct from every path vertex.
bool fork_path(const Host& rows, int current, int steps, Mask unused) {
    Mask pred=unused & ~rows[current];
    if (steps==0) return pop(pred)>=2;
    while (pred) {
        int x=take(pred);
        if (fork_path(rows,x,steps-1,unused^bit(x))) return true;
    }
    return false;
}

std::uint64_t census() {
    std::uint64_t total=0;
    for (int r=0; r<=3; ++r) {
        int n=r+4;
        Host rows(n,0);
        std::vector<Arc> pairs;
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
            pairs.emplace_back(i,j); rows[i]|=bit(j);
        }
        Mask count=bit(static_cast<int>(pairs.size()));
        for (Mask k=0; k<count; ++k) {
            if (k) {
                auto [i,j]=pairs[__builtin_ctz(k)];
                rows[i]^=bit(j); rows[j]^=bit(i);
            }
            bool found=false;
            for (int i=0; i<n && !found; ++i)
                found=fork_path(rows,i,r,(bit(n)-1)^bit(i));
            if (!found) throw std::runtime_error("missing forked path in the marked set");
        }
        total+=count;
    }
    return total;
}

// 0=g, 1=p, 2=c, 3=y, 4=a, 5=b, 6=z; then the r spine vertices.
Tree branch(int r) {
    Tree t{{1,0},{1,2},{3,0},{4,2},{5,2},{2,6}};
    int previous=0;
    for (int j=0; j<r; ++j) {t.emplace_back(previous,7+j); previous=7+j;}
    return t;
}

int main() {
    auto total=census();
    std::mt19937 rng(19001624);
    int checked=0, lower=0;
    for (int r=0; r<=5; ++r) {
        Tree tree=branch(r);
        int endpoint=r==0 ? 0 : 6+r;
        int n=2*r+11;
        for (int trial=0; trial<24; ++trial) {
            Host rows=make_host(n,trial,rng);
            int bad=0;
            for (int u=0; u<n; ++u) {
                std::vector<int> f(7+r,-1);
                f[endpoint]=u;
                if (extend_map(rows,tree,f,(bit(n)-1)^bit(u))) inspect_copy(rows,tree,f);
                else ++bad;
            }
            if (bad>r+3) throw std::runtime_error("marked-root bound failed");
            ++checked;
        }
        for (int k : {0,2,8}) {
            int order=r+3+k;
            Host rows(order,0);
            for (int i=0; i<order; ++i) for (int j=i+1; j<order; ++j) {
                bool forward=j>=3 || (i+1)%3==j;
                rows[forward?i:j]|=bit(forward?j:i);
            }
            for (int u=0; u<r+3; ++u)
                if (fork_path(rows,u,r,(bit(order)-1)^bit(u)))
                    throw std::runtime_error("a forbidden root works in the obstruction");
            ++lower;
        }
    }
    // Add u2→v, w→v, h→w and four leaves entering h.
    Tree tree=branch(2);
    for (Arc arc : Tree{{8,9},{10,9},{11,10},{12,11},{13,11},{14,11},{15,11}}) tree.push_back(arc);
    for (int trial=0; trial<130; ++trial) {
        Host rows=make_host(24,trial,rng);
        std::vector<int> f(16,-1);
        if (!extend_map(rows,tree,f,bit(24)-1)) throw std::runtime_error("missing 16-vertex tree");
        inspect_copy(rows,tree,f);
    }
    std::cout << "Backbone found in all " << total << " labelled mark tournaments of orders 4 through 7.\n"
              << "Checked every root of the full branch on " << checked << " hosts at cutoffs 2r+11 for r=0..5.\n"
              << "Checked every forbidden root in " << lower << " padded extremal hosts.\n"
              << "Verified all 16 positions and 15 arcs of the full tree on 130 hosts of order 24.\n";
}
