// Exhaustive experiment for the seven-vertex branch with i=2, k=1.
// Each row is the bit set of vertices beaten by its vertex.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <vector>

using Rows = std::array<unsigned, 8>;
using Index = std::array<std::array<int, 8>, 8>;

static bool arc(const Rows& rows, int u, int v) {
    return (rows[u] & (1u << v)) != 0;
}

static bool admits(const Rows& rows, int n, int g, bool incoming) {
    const unsigned all = (1u << n) - 1;
    for (int p = 0; p < n; ++p) {
        if (!arc(rows, p, g)) continue;
        for (int c = 0; c < n; ++c) {
            if (c == g || !arc(rows, p, c)) continue;
            const unsigned free = all & ~((1u << p) | (1u << c) | (1u << g));
            for (int leaf = 0; leaf < n; ++leaf) {
                if (!(free & (1u << leaf))) continue;
                if (!(incoming ? arc(rows, leaf, g) : arc(rows, g, leaf))) continue;
                const unsigned rest = free & ~(1u << leaf);
                if (__builtin_popcount(rest & ~rows[c]) >= 2 && (rest & rows[c]))
                    return true;
            }
        }
    }
    return false;
}

static unsigned permute(unsigned mask, const std::vector<int>& image, const Index& index) {
    unsigned result = 0;
    for (int i = 0; i < static_cast<int>(image.size()); ++i) {
        for (int j = i + 1; j < static_cast<int>(image.size()); ++j) {
            int a = image[i], b = image[j];
            unsigned bit = (mask >> index[i][j]) & 1u;
            if (a > b) {
                std::swap(a, b);
                bit ^= 1u;
            }
            result |= bit << index[a][b];
        }
    }
    return result;
}

static bool check(int n, int expected_classes, int expected_in, int expected_out) {
    const int m = n - 1;
    Index index{};
    int pairs = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            index[i][j] = pairs++;
    std::vector<bool> seen(1u << pairs);
    int classes = 0, min_in = n, min_out = n;
    for (unsigned mask = 0; mask < seen.size(); ++mask) {
        if (seen[mask]) continue;
        ++classes;
        std::vector<int> image(m);
        std::iota(image.begin(), image.end(), 0);
        do {
            seen[permute(mask, image, index)] = true;
        } while (std::next_permutation(image.begin(), image.end()));

        Rows base{};
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                int a = i, b = j;
                if (mask & (1u << index[i][j])) std::swap(a, b);
                base[a] |= 1u << b;
            }
        }
        // Extend every base representative by all possible incidences of vertex m.
        for (unsigned edges = 0; edges < (1u << m); ++edges) {
            Rows rows = base;
            rows[m] = edges;
            for (int j = 0; j < m; ++j)
                if (!(edges & (1u << j))) rows[j] |= 1u << m;
            int inward = 0, outward = 0;
            for (int g = 0; g < n; ++g) {
                inward += admits(rows, n, g, true);
                outward += admits(rows, n, g, false);
            }
            min_in = std::min(min_in, inward);
            min_out = std::min(min_out, outward);
        }
    }
    std::cout << "n=" << n << ", base classes=" << classes
              << ", minimum possible g (in/out)=" << min_in << "/" << min_out << '\n';
    return classes == expected_classes && min_in == expected_in && min_out == expected_out;
}

int main() {
    return check(6, 12, 0, 0) && check(7, 56, 2, 3) && check(8, 456, 5, 5) ? 0 : 1;
}
