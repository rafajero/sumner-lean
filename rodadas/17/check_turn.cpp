// Independent enumeration of the two-mark condition and a direct tree embedding search.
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

// Best number of additional predecessors of a target accessible from this mark.
int capacity(const Host& out, int w) {
    int best = -1;
    Mask neighbours = out[w];
    while (neighbours) {
        int v = take(neighbours);
        int indegree = static_cast<int>(out.size())-1-pop(out[v]);
        best = std::max(best, indegree-1);
    }
    return best;
}

void enumerate() {
    std::uint64_t total = 0;
    for (int n=2; n<=7; ++n) {
        std::vector<Arc> pairs;
        for (int i=0; i<n; ++i)
            for (int j=i+1; j<n; ++j) pairs.emplace_back(i,j);
        const Mask limit = bit(static_cast<int>(pairs.size()));
        Host out(n,0);
        for (auto [i,j] : pairs) out[i] |= bit(j);
        int worst = n;
        for (Mask index=0; index<limit; ++index) {
            // A Gray-code walk changes exactly one tournament edge at a time.
            if (index) {
                auto [i,j] = pairs[__builtin_ctz(index)];
                out[i] ^= bit(j);
                out[j] ^= bit(i);
            }
            std::vector<int> best(n);
            for (int w=0; w<n; ++w) best[w]=capacity(out,w);
            for (auto [i,j] : pairs) worst=std::min(worst,std::max(best[i],best[j]));
        }
        if (worst != (n-1)/3) throw std::runtime_error("unexpected pair threshold");
        total += limit;
    }
    std::cout << "All " << total << " labelled tournaments of orders 2 through 7, all marked pairs: exact capacity verified.\n";
}

void check_extremal() {
    for (int m=1; m<=10; ++m) {
        Host rows(3*m,0);
        for (int i=0; i<3*m; ++i) {
            for (int j=i+1; j<3*m; ++j) {
                bool forward;
                if (j<=m) forward=true;           // transitive A followed by v
                else if (i<m) forward=false;      // regular block beats A
                else if (i==m) forward=true;      // v beats regular block
                else forward=(j-i)<=m-1;
                if (forward) rows[i]|=bit(j); else rows[j]|=bit(i);
            }
        }
        if (std::max(capacity(rows,m-1),capacity(rows,m)) != m-1)
            throw std::runtime_error("extremal construction");
    }
    std::cout << "The specified two marks fail at order 3m for m=1,...,10.\n";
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

void check_example() {
    // 0=h, 1,2=stem, (3,4),(5,6)=outer/inner bends, 7=g, 8=p, 9=c,
    // 10=y, 11,12 point to c, 13 points away from c, 14..18 point to h.
    Tree tree{{0,1},{1,2},{2,3},{4,3},{4,5},{5,6},{7,6},
              {8,7},{8,9},{7,10},{11,9},{12,9},{9,13}};
    for (int i=14; i<19; ++i) tree.emplace_back(i,0);
    std::mt19937 rng(171921);
    for (int test=0; test<130; ++test) {
        Host out(21,0);
        for (int i=0; i<21; ++i) for (int j=i+1; j<21; ++j) {
            bool forward = test==0 || (test==1 ? j-i<=10 : (rng()&1));
            if (forward) out[i]|=bit(j); else out[j]|=bit(i);
        }
        std::vector<int> f(19,-1);
        if (!extend_map(out,tree,f,bit(21)-1)) throw std::runtime_error("missing tree");
        Mask seen=0;
        for (int x : f) seen |= bit(x);
        if (pop(seen)!=19 || tree.size()!=18) throw std::runtime_error("wrong witness size");
        for (auto [u,v] : tree) if (!(out[f[u]]&bit(f[v]))) throw std::runtime_error("missing arc");
    }
    std::cout << "19-vertex tree: 18 arcs and injectivity verified on 130 hosts of order 21 (transitive, cyclic, 128 seeded random).\n";
}

int main() {
    enumerate();
    check_extremal();
    check_example();
}
