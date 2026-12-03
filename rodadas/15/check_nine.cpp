// Independent exhaustive check: three marked vertices, six other vertices,
// and every one of the 2^18 cross-edge orientations for each pair of blocks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Rows = std::array<unsigned, 9>;

static std::vector<Rows> representatives(int size, int offset) {
    int index[6][6]{};
    int count = 0;
    for (int i = 0; i < size; ++i)
        for (int j = i + 1; j < size; ++j) index[i][j] = count++;
    std::vector<bool> seen(1u << count);
    std::vector<Rows> result;
    for (unsigned mask = 0; mask < seen.size(); ++mask) {
        if (seen[mask]) continue;
        Rows rows{};
        for (int i = 0; i < size; ++i) {
            for (int j = i + 1; j < size; ++j) {
                const bool backwards = mask & (1u << index[i][j]);
                int src = backwards ? j : i, dst = backwards ? i : j;
                rows[src + offset] |= 1u << (dst + offset);
            }
        }
        result.push_back(rows);
        std::vector<int> perm(size);
        std::iota(perm.begin(), perm.end(), 0);
        do {
            unsigned image = 0;
            for (int i = 0; i < size; ++i) {
                for (int j = i + 1; j < size; ++j) {
                    int a = perm[i], b = perm[j];
                    bool backwards = mask & (1u << index[i][j]);
                    if (a > b) { std::swap(a, b); backwards = !backwards; }
                    if (backwards) image |= 1u << index[a][b];
                }
            }
            seen[image] = true;
        } while (std::next_permutation(perm.begin(), perm.end()));
    }
    return result;
}

static bool embeds(const Rows& wins) {
    constexpr unsigned all = (1u << 9) - 1;
    for (int g = 0; g < 3; ++g) {
        const unsigned predecessors = all & ~((1u << g) | wins[g]);
        for (unsigned parents = predecessors; parents; parents &= parents - 1) {
            const int p = __builtin_ctz(parents);
            for (unsigned cs = wins[p] & ~(1u << g); cs; cs &= cs - 1) {
                const int c = __builtin_ctz(cs);
                const unsigned free = all & ~((1u << g) | (1u << p) | (1u << c));
                for (unsigned ys = free & wins[g]; ys; ys &= ys - 1) {
                    const unsigned y = ys & -ys;
                    const unsigned pool = free & ~y;
                    if (__builtin_popcount(pool & ~wins[c]) >= 2 && (pool & wins[c]))
                        return true;
                }
            }
        }
    }
    return false;
}

int main() {
    const auto marked = representatives(3, 0);
    const auto outside = representatives(6, 3);
    if (marked.size() != 2 || outside.size() != 56) return 1;
    std::uint64_t checked = 0;
    for (const Rows& left : marked) {
        for (const Rows& right : outside) {
            Rows rows{};
            for (int i = 0; i < 9; ++i) rows[i] = left[i] | right[i];
            for (int i = 0; i < 3; ++i) rows[i] |= 0x1f8u;
            for (unsigned step = 0; step < (1u << 18); ++step) {
                if (step) {
                    // Gray-code transition: reverse exactly one cross edge.
                    const int bit = __builtin_ctz(step), g = bit / 6, u = 3 + bit % 6;
                    rows[g] ^= 1u << u;
                    rows[u] ^= 1u << g;
                }
                if (!embeds(rows)) {
                    std::cerr << "Failure at cross orientation " << step << '\n';
                    return 1;
                }
                ++checked;
            }
        }
    }
    std::cout << "n=9, three marked, outgoing: " << checked
              << " block representatives and cross orientations checked; zero failures.\n";
    return checked == 29360128 ? 0 : 1;
}
