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

std::uint64_t census() {
    std::uint64_t count=0;
    for (int n=1; n<=7; ++n) {
        std::vector<int> threshold(n+1,n+1);
        for (int k=1; k<=n; ++k)
            for (int s=1; s<=n; ++s)
                if (score_test(n,s,k)) {threshold[k]=s; break;}
        std::vector<Arc> pairs;
        Host rows(n,0);
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j)
            {pairs.emplace_back(i,j); rows[i]|=bit(j);}
        for (Mask num=0; num<bit(static_cast<int>(pairs.size())); ++num) {
            if (num) {
                auto [u,v]=pairs[__builtin_ctz(num)];
                rows[u]^=bit(v); rows[v]^=bit(u);
            }
            for (int k=1; k<=n; ++k) {
                if (threshold[k]>n) continue;
                Mask good=0;
                for (int i=0; i<n; ++i) if (n-1-pop(rows[i])>=k) good|=bit(i);
                int bad=0;
                for (Mask row : rows) if (!(row&good)) ++bad;
                if (bad>=threshold[k]) throw std::runtime_error("failed score certificate");
            }
            ++count;
        }
    }
    return count;
}

// 0=g, 1=p, 2=c, 3=y, 4=a, 5=b, 6=z, followed by u1,...,ur.
Tree short_tree(int r) {
    Tree tr{{1,0},{1,2},{3,0},{4,2},{5,2},{2,6}};
    int prev=0;
    for (int i=0; i<r; ++i) {tr.emplace_back(prev,7+i); prev=7+i;}
    return tr;
}
Tree full_tree(int r,int t) {
    auto tree=short_tree(r);
    int g=(r ? 6+r : 0), v=7+r, w=v+1, h=w+1;
    tree.emplace_back(g,v); tree.emplace_back(w,v); tree.emplace_back(h,w);
    for (int j=1; j<=4; ++j) tree.emplace_back(h+j,h);
    for (int j=1; j<=t; ++j) tree.emplace_back(h+4+j,v);
    if (static_cast<int>(tree.size())!=r+t+13) throw std::runtime_error("wrong tree order");
    return tree;
}

int main() {
    auto total=census();
    std::mt19937 rng(21001823);
    int checked_roots=0, family=0, numeric18=0, numeric17=0;
    for (int r=0; r<=4; ++r) {
        int n=2*r+9, root=(r ? 6+r : 0);
        auto short_tr=short_tree(r);
        for (int mode=0; mode<36; ++mode) {
            auto rows=make_host(n,mode,rng);
            int bad=0;
            for (int u=0; u<n; ++u) {
                std::vector<int> f(7+r,-1);
                f[root]=u;
                if (extend_map(rows,short_tr,f,(bit(n)-1)^bit(u))) inspect_copy(rows,short_tr,f);
                else ++bad;
                ++checked_roots;
            }
            if (bad>r+3) throw std::runtime_error("too many excluded short roots");
        }
        for (int t=0; t<=3; ++t) {
            auto tr=full_tree(r,t);
            int host=t ? 2*r+2*t+15 : 2*r+16;
            int trials=(r==3 && t<=1) ? 130 : 12;
            for (int mode=0; mode<trials; ++mode) {
                auto rows=make_host(host,mode,rng);
                std::vector<int> f(r+t+14,-1);
                if (!extend_map(rows,tr,f,bit(host)-1)) throw std::runtime_error("missing tree");
                inspect_copy(rows,tr,f); ++family;
                if (r==3 && t==1) ++numeric18;
                if (r==3 && t==0) ++numeric17;
            }
        }
    }
    std::cout << "Score certificate checked on all " << total << " labeled tournaments of orders 1..7.\n"
              << "Checked " << checked_roots << " prescribed short-tree roots at the improved cutoffs 2r+9.\n"
              << "Verified injectivity and all arcs in " << family << " full tree/host instances.\n"
              << "These include " << numeric18 << " hosts of order 23 for the 18-vertex tree and "
              << numeric17 << " hosts of order 22 for the 17-vertex tree.\n";
}
