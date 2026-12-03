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

// Labels 0..6 form the core. After them come the path vertices in order
// from the core outwards, then the hub and its two groups of leaves.
Tree word_tree(const std::vector<int>& word, bool s, bool d, int a, int b) {
    Tree edges{{1,0},{1,2},{4,2},{5,2},{2,6}};
    auto add = [&](bool forward, int x, int y) {
        edges.emplace_back(forward ? x : y, forward ? y : x);
    };
    add(d,0,3);
    int root=0, next=7;
    for (auto it=word.rbegin(); it!=word.rend(); ++it) {
        add(*it,next,root); root=next++;
    }
    int hub=next++;
    add(s,hub,root);
    for (int i=0; i<a; ++i) add(s,next++,hub);
    for (int i=0; i<b; ++i) add(s,hub,next++);
    if (next!=static_cast<int>(edges.size())+1) throw std::runtime_error("wrong tree order");
    return edges;
}

void check_tree(const Tree& tree, const Host& rows) {
    int order=static_cast<int>(rows.size());
    std::vector<int> f(tree.size()+1,-1);
    if (!extend_map(rows,tree,f,bit(order)-1)) throw std::runtime_error("failed to embed tree");
    inspect_copy(rows,tree,f);
}

// Process the word from the core end, completing a piece at each change
// of direction. The remaining prefix is the run nearest to the hub.
void validate_decomposition(const std::vector<int>& word) {
    std::vector<std::pair<int,int>> pieces;
    int len=0, value=0;
    for (auto it=word.rbegin(); it!=word.rend(); ++it) {
        if (len==0 || *it==value) { ++len; value=*it; }
        else { pieces.emplace_back(value,len-1); len=0; }
    }
    std::vector<int> decoded(len,value);
    for (auto it=pieces.rbegin(); it!=pieces.rend(); ++it) {
        decoded.push_back(!it->first);
        decoded.insert(decoded.end(), it->second+1,it->first);
    }
    if (decoded!=word) throw std::runtime_error("word changed after decoding");
}

int main() {
    std::mt19937 rng(20001724);
    int words=0, checked=0;
    for (int length=0; length<=12; ++length) {
        for (int mask=0; mask<(1<<length); ++mask) {
            std::vector<int> word(length);
            for (int i=0; i<length; ++i) word[i]=(mask>>i)&1;
            validate_decomposition(word);
            ++words;
            if (length>5) continue;
            for (bool s : {false,true}) for (bool d : {false,true}) {
                Tree tree=word_tree(word,s,d,1,1);
                int host=2*static_cast<int>(tree.size()+1)-2;
                for (int trial=0; trial<3; ++trial) {
                    check_tree(tree,make_host(host,trial,rng)); ++checked;
                }
            }
        }
    }
    // Independent adjacency list for h→w→v←u3←u2←u1←g, with four leaves
    // entering h. Deleting h and its leaves gives the rooted two-mark branch.
    Tree branch{{1,0},{1,2},{3,0},{4,2},{5,2},{2,6},{0,7},{7,8},{8,9},{9,10},{11,10}};
    Tree full=branch;
    for (Arc arc : Tree{{12,11},{13,12},{14,12},{15,12},{16,12}}) full.push_back(arc);
    Tree from_word=word_tree({1,0,0,0,0},true,false,4,0);
    auto sorted=[](Tree edges) {std::sort(edges.begin(),edges.end()); return edges;};
    if (sorted(full)!=sorted(from_word)) throw std::runtime_error("numeric example differs from word");
    int tested=0;
    for (int trial=0; trial<64; ++trial) {
        Host rows=make_host(19,trial,rng);
        int bad=0;
        for (int w=0; w<19; ++w) {
            std::vector<int> f(12,-1);
            f[11]=w;
            if (extend_map(rows,branch,f,(bit(19)-1)^bit(w))) inspect_copy(rows,branch,f);
            else ++bad;
            ++tested;
        }
        if (bad>1 || (trial==0 && bad!=1)) throw std::runtime_error("unexpected marked-root count");
    }
    for (int trial=0; trial<130; ++trial) check_tree(full,make_host(24,trial,rng));
    std::cout << "Decoded all " << words << " orientation words of lengths 0 through 12.\n"
              << "Verified all arcs and vertex assignments in " << checked << " word/host instances.\n"
              << "Checked " << tested << " roots on 64 hosts of order 19, with at most one bad root each.\n"
              << "Verified all 17 vertices and 16 arcs in 130 tournaments of order 24.\n";
}
