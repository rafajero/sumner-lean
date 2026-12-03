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

// For every k and s that pass the arithmetic test, a set of s marks must
// hit the tails of arcs leading to a vertex of indegree at least k.
bool score_test(int n, int s, int k) {
    for (int b=0; b<2*k; ++b) {
        int internal=b*std::max(0,b-1);
        int cross=2*std::max(0,n-b)*std::max(0,s-1);
        if (internal+cross<=2*b*(k-1)) return false;
    }
    return true;
}

struct Cut { int k,u,s; };

std::uint64_t census() {
    std::uint64_t total=0;
    for (int n=1; n<=7; ++n) {
        std::vector<Cut> tests;
        for (int k=1; k<=n; ++k) for (int u=1; u<=n; ++u) {
            int loss=2*u-1;
            for (int s=loss+1; s<=n; ++s) {
                if (score_test(n-loss,s-loss,k)) { tests.push_back({k,u,s}); break; }
            }
        }
        std::vector<Arc> pairs;
        Host rows(n,0);
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j)
            {pairs.emplace_back(i,j); rows[i]|=bit(j);}
        for (Mask num=0; num<bit(static_cast<int>(pairs.size())); ++num) {
            if (num) {
                auto [a,b]=pairs[__builtin_ctzll(num)];
                rows[a]^=bit(b); rows[b]^=bit(a);
            }
            for (auto test : tests) {
                Mask good=0;
                for (int i=0; i<n; ++i) {
                    int out=pop(rows[i]);
                    if (n-1-out>=test.k && out>=test.u) good|=bit(i);
                }
                int bad=0;
                for (Mask out : rows) if (!(out&good)) ++bad;
                if (bad>=test.s) throw std::runtime_error("two-sided score failed");
            }
            ++total;
        }
    }
    return total;
}

// Two regular, odd-order tournaments with every cross edge pointing down.
Host obstruction(int k,int u) {
    int top=2*k-1, bot=2*u-1, n=top+bot;
    Host g(n,0);
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        bool forward = i<top && j>=top;
        if (j<top) forward=j-i<=k-1;
        if (i>=top) forward=j-i<=u-1;
        g[forward?i:j] |= bit(forward?j:i);
    }
    return g;
}

// The word is read from the neighbour of v inwards to g. The edges to v
// from its two path neighbours stay fixed. Core labels follow round 21.
Tree make_tree(int len, Mask word, bool core_out, int t, int u) {
    Tree tree{{1,0},{1,2},{4,2},{5,2},{2,6}};
    tree.emplace_back(core_out?0:3,core_out?3:0);
    int prev=0,next=7;
    for (int i=len-1; i>=0; --i) {
        if (word&bit(i)) tree.emplace_back(next,prev);
        else tree.emplace_back(prev,next);
        prev=next++;
    }
    int v=next++, w=next++, h=next++;
    tree.emplace_back(prev,v); tree.emplace_back(w,v); tree.emplace_back(h,w);
    for (int i=0;i<4;++i) tree.emplace_back(next++,h);
    for (int i=0;i<t;++i) tree.emplace_back(next++,v);
    for (int i=0;i<u;++i) tree.emplace_back(v,next++);
    if (next!=len+t+u+14 || static_cast<int>(tree.size())!=next-1)
        throw std::runtime_error("incorrect vertex labels");
    return tree;
}

void inspect(const Tree& tree,const Host& rows) {
    std::vector<int> f(tree.size()+1,-1);
    if (!extend_map(rows,tree,f,bit(static_cast<int>(rows.size()))-1))
        throw std::runtime_error("tree missing");
    inspect_copy(rows,tree,f);
}

int main() {
    auto total=census();
    std::mt19937 rng(22001924);
    int sharp=0, numeric=0, directed=0, words=0;
    for (int k=1;k<=10;++k) for (int u=1;u<=7;++u) {
        auto g=obstruction(k,u); int n=static_cast<int>(g.size());
        for (auto row:g) if (n-1-pop(row)>=k && pop(row)>=u)
            throw std::runtime_error("obstruction admits requested centre");
        ++sharp;
    }
    auto target=make_tree(3,0,false,1,1);
    for (int mode=0;mode<130;++mode) {inspect(target,make_host(24,mode,rng));++numeric;}
    for (int r=0;r<=4;++r) for (int t=0;t<=3;++t) for (int u=1;u<=3;++u) {
        int n=(u==1 && t>=1 && r+t>=2) ? 2*r+2*t+16 : 2*r+2*t+2*u+19;
        auto tr=make_tree(r,0,false,t,u);
        for (int mode=0;mode<4;++mode) {inspect(tr,make_host(n,mode,rng));++directed;}
    }
    for (int l=0;l<=4;++l) for (Mask word=0;word<bit(l);++word)
        for (bool d:{false,true}) for (int t=0;t<=2;++t) for (int u=0;u<=2;++u) {
            auto tr=make_tree(l,word,d,t,u);
            int n=2*(l+t+u+14)-2;
            for (int mode=0;mode<3;++mode) {inspect(tr,make_host(n,mode,rng));++words;}
        }
    std::cout << "Two-sided certificate checked on all " << total << " labelled tournaments of orders 1..7.\n"
              << "Verified degree obstructions for " << sharp << " choices of the two thresholds.\n"
              << "Verified every vertex and arc of the 19-vertex target in " << numeric << " hosts of order 24.\n"
              << "Checked " << directed << " directed-arm and " << words << " orientation-word tree/host instances.\n";
}
