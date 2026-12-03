// Check a fixed pair, 0 -> 1. Quotient only by relabellings of the unmarked
// vertices, and restore orbit sizes to count all labelled hosts.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Rows = std::array<unsigned, 8>;
int bits(unsigned mask) { return __builtin_popcount(mask); }

bool embeds(const Rows& out, int n, int incoming, int outgoing) {
    const unsigned vertices = (1u << n) - 1;
    for (int g : {0, 1}) {
        for (int p = 0; p < n; ++p) {
            if (!(out[p] & (1u << g))) continue;
            for (int c = 0; c < n; ++c) {
                if (g == c || !(out[p] & (1u << c))) continue;
                const unsigned free = vertices & ~((1u << g) | (1u << p) | (1u << c));
                if (bits(free & out[c]) >= outgoing && bits(free & ~out[c]) >= incoming)
                    return true;
            }
        }
    }
    return false;
}

void verify(int n, int incoming, int outgoing, bool expect_universal) {
    const int m = n-2;
    int edge[6][6]{}, count = 0;
    for (int i=0; i<m; ++i) for (int j=i+1; j<m; ++j) edge[i][j] = count++;
    std::vector<bool> seen(1u << count);
    std::uint64_t hosts=0, failures=0;
    for (unsigned mask=0; mask<seen.size(); ++mask) {
        if (seen[mask]) continue;
        std::vector<int> perm(m);
        std::iota(perm.begin(), perm.end(), 0);
        unsigned orbit = 0;
        do {
            unsigned image = 0;
            for (int i=0; i<m; ++i) for (int j=i+1; j<m; ++j) {
                int a=perm[i], b=perm[j];
                bool reverse = (mask >> edge[i][j]) & 1u;
                if (a>b) { std::swap(a,b); reverse = !reverse; }
                if (reverse) image |= 1u << edge[a][b];
            }
            if (!seen[image]) { seen[image]=true; ++orbit; }
        } while (std::next_permutation(perm.begin(),perm.end()));
        Rows base{};
        base[0] = 1u << 1;
        for (int i=0; i<m; ++i) for (int j=i+1; j<m; ++j) {
            int a=i+2, b=j+2;
            if (mask & (1u << edge[i][j])) std::swap(a,b);
            base[a] |= 1u << b;
        }
        for (unsigned cross=0; cross<(1u << (2*m)); ++cross) {
            Rows out=base;
            for (int g : {0,1}) for (int j=0; j<m; ++j) {
                if (cross & (1u << (g*m+j))) out[j+2] |= 1u << g;
                else out[g] |= 1u << (j+2);
            }
            // Swapping the labels 0,1 accounts for the other marked-edge direction.
            hosts += 2*orbit;
            if (!embeds(out,n,incoming,outgoing)) failures += 2*orbit;
        }
    }
    if (hosts != (std::uint64_t{1} << (n*(n-1)/2)) || (failures==0) != expect_universal)
        throw std::runtime_error("unexpected coverage or threshold");
    std::cout << "n=" << n << ", in=" << incoming << ", out=" << outgoing
              << ", labelled hosts=" << hosts << ", failing fixed pair=" << failures << '\n';
}
int main() {
    verify(6,2,0,false);
    verify(7,2,0,true);
    verify(7,2,1,false);
    verify(8,2,1,true);
    verify(7,1,2,false);
    verify(8,1,2,true);
}
