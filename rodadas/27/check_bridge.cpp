// Direct injective-map search from round 26, with independent literal arc lists below.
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

struct Arm {
    Tree arcs;
    int tip;
    int size() const { return int(arcs.size())+1; }
};

// Literal roles: p,y,g,u1,u2,u3,x,c,a,b,z. New labels subdivide u1→u2 and extend u3.
Arm arm(int s,int r,bool outward) {
    if (outward && (s!=0 || r!=0)) throw std::runtime_error("untested outward model");
    Arm a{{{0,2},{1,2},{2,3},{4,5},{0,7},{8,7},{9,7},{7,10}},5};
    a.arcs.emplace_back(outward?4:6,outward?6:4);
    int next=11,previous=3;
    while (s-->0) {
        a.arcs.emplace_back(previous,next);
        previous=next++;
    }
    a.arcs.emplace_back(previous,4);
    while (r-->0) {
        a.arcs.emplace_back(a.tip,next);
        a.tip=next++;
    }
    return a;
}

void check_leaf(std::mt19937& rng) {
    auto flipped=arm(0,0,true);
    auto original=arm(0,0,false);
    auto old=std::find(original.arcs.begin(),original.arcs.end(),Arc{6,4});
    if (old==original.arcs.end()) throw std::runtime_error("lost initial leaf");
    *old={4,6};
    if (original.arcs!=flipped.arcs) throw std::runtime_error("changed more than the one edge");
    int hosts=0,mark_sets=0;
    for (int mode=0;mode<35;++mode) {
        auto host=make_host(16,mode,rng);
        if (mode==3) {
            host=make_host(16,0,rng);
            host[0]^=bit(2);
            host[2]|=bit(0);
        }
        Mask roots=0;
        for (int t=0;t<16;++t)
            if (fits(host,flipped.arcs,flipped.tip,bit(t))) roots|=bit(t);
        if (mode==3 && (roots & (bit(6)-1))) throw std::runtime_error("six-mark obstruction failed");
        for (Mask marks=0;marks<bit(16);++marks) {
            if (pop(marks)!=7) continue;
            if (!(roots & marks)) throw std::runtime_error("seven-mark upper bound failed");
            ++mark_sets;
        }
        ++hosts;
    }
    std::cout << "Reversed leaf: explicit 16-vertex/six-mark obstruction; " << mark_sets
              << " seven-mark sets over " << hosts << " hosts checked.\n" << std::flush;
}

// Direct, exhaustive test of the generic bridge with two rooted edges. All
// edge orientations, labelled hosts of order six, and triples of marks are used.
void check_small_bridges() {
    std::uint64_t cases=0;
    std::array<Mask,20> triples{};
    int pos=0;
    for (Mask m=0;m<64;++m) if (pop(m)==3) triples[pos++]=m;
    for (unsigned code=0;code<(1u<<15);++code) {
        Host rows(6);
        int shift=0;
        for (int i=0;i<6;++i) for (int j=i+1;j<6;++j) {
            bool forward=code & (1u<<shift++);
            rows[forward?i:j]|=bit(forward?j:i);
        }
        for (int kind=0;kind<8;++kind) {
            Mask possible=0;
            for (int a=0;a<6;++a) for (int b=0;b<6;++b) {
                if (a==b || bool(rows[a]&bit(b))!=bool(kind&1)) continue;
                for (int x=0;x<6;++x) {
                    if (x==a || x==b || bool(rows[a]&bit(x))!=bool(kind&2)) continue;
                    for (int y=0;y<6;++y) {
                        if (y==a || y==b || y==x || bool(rows[b]&bit(y))!=bool(kind&4)) continue;
                        possible |= bit(a)|bit(b);
                    }
                }
            }
            for (Mask m:triples) {
                if (!(m&possible)) throw std::runtime_error("tiny bridge failed");
                ++cases;
            }
        }
    }
    std::cout << cases << " six-vertex host/orientation/mark configurations for two rooted edges checked.\n" << std::flush;
}

// In the ordered transitive fixture, construct a topological injection at a
// marked position directly. This avoids exploring permutations of large branches.
bool fits_in_order(const Host& host,const Tree& tree,int root,Mask marks) {
    int n=int(tree.size())+1,h=int(host.size());
    Host reachable(n),incoming(n);
    for (auto [i,j]:tree) { reachable[i]|=bit(j); incoming[j]|=bit(i); }
    for (int k=0;k<n;++k)
        for (int i=0;i<n;++i)
            if (reachable[i]&bit(k)) reachable[i]|=reachable[k];
    std::array<std::vector<int>,3> groups;
    Mask remaining=bit(n)-1;
    while (remaining) {
        Mask choices=remaining;
        bool removed=false;
        while (choices) {
            int i=take(choices);
            if (incoming[i]&remaining) continue;
            if (i!=root) {
                int g=(reachable[i]&bit(root))?0:((reachable[root]&bit(i))?2:1);
                groups[g].push_back(i);
            }
            remaining^=bit(i);
            removed=true;
        }
        if (!removed) throw std::runtime_error("directed cycle in literal tree");
    }
    int ancestors=int(groups[0].size()),descendants=int(groups[2].size());
    while (marks) {
        int k=take(marks);
        if (ancestors>k || descendants>h-1-k || n>h) continue;
        int before=std::max(ancestors,n-h+k),next=0;
        std::vector<int> f(n,-1);
        for (int i:groups[0]) f[i]=next++;
        for (int i:groups[1]) {
            if (next==before) next=k+1;
            f[i]=next++;
        }
        if (next==before) next=k+1;
        f[root]=k;
        for (int i:groups[2]) f[i]=next++;
        inspect_copy(host,tree,f);
        return true;
    }
    return false;
}

void check_full_bridges(std::mt19937& rng) {
    const std::vector<Arm> models{arm(0,0,true),arm(0,0,false),arm(3,0,false),
                                  arm(1,2,false),arm(2,3,false)};
    int tests=0;
    for (const auto& a:models) for (const auto& b:models) for (bool forward:{false,true}) {
        int n=a.size()+b.size(), size=2*n-10;
        Tree tree=a.arcs;
        for (auto [i,j]:b.arcs) tree.emplace_back(a.size()+i,a.size()+j);
        int ta=a.tip,tb=a.size()+b.tip;
        tree.emplace_back(forward?ta:tb,forward?tb:ta);
        for (int mode=0;mode<10;++mode) {
            auto rows=make_host(size,mode,rng);
            std::vector<int> order(size);
            std::iota(order.begin(),order.end(),0);
            for (int sample=0;sample<3;++sample) {
                if (sample) std::shuffle(order.begin(),order.end(),rng);
                Mask marks=0;
                for (int i=0;i<n-9;++i) marks|=bit(order[i]);
                auto verify=mode==0 ? fits_in_order : fits;
                int first=forward?ta:tb,second=forward?tb:ta;
                if (!verify(rows,tree,first,marks) && !verify(rows,tree,second,marks))
                    throw std::runtime_error("full arm-to-arm bridge failed");
                ++tests;
            }
        }
    }
    std::cout << tests << " whole-tree embeddings with a marked bridge endpoint checked.\n";
}

int main() {
    std::mt19937 rng(20261204);
    check_leaf(rng);
    check_small_bridges();
    check_full_bridges(rng);
}
