// Independent enumeration, using only elementary tests on the host adjacency.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

int main() {
    for (const int n : {5, 6, 7}) {
        const int pairs = n * (n - 1) / 2;
        const unsigned total = 1u << pairs;
        std::array<unsigned, 8> distribution{};
        for (unsigned mask = 0; mask < total; ++mask) {
            std::array<unsigned, 7> out{};
            int bit = 0;
            for (int i = 0; i < n; ++i) {
                for (int j = i + 1; j < n; ++j, ++bit) {
                    if ((mask >> bit) & 1u) out[j] |= 1u << i;
                    else out[i] |= 1u << j;
                }
            }
            unsigned possible = 0;
            for (int p = 0; p < n; ++p) {
                for (int c = 0; c < n; ++c) {
                    if (!(out[p] & (1u << c))) continue;
                    // p beats c, so p cannot occupy either leaf of c.
                    unsigned candidates = out[p] & ~(1u << c);
                    for (int g = 0; g < n; ++g) {
                        if (!(candidates & (1u << g))) continue;
                        unsigned leaves = out[c] & ~(1u << g);
                        if (leaves && (leaves & (leaves - 1))) possible |= 1u << g;
                    }
                }
            }
            int endpoints = 0;
            for (int i = 0; i < n; ++i) endpoints += (possible >> i) & 1u;
            ++distribution[endpoints];
        }
        int minimum = 0;
        while (minimum <= n && distribution[minimum] == 0) ++minimum;
        int expected = n == 5 ? 2 : n == 6 ? 3 : 6;
        if (minimum != expected) throw std::runtime_error("endpoint count mismatch");
        std::cout << n << " vertices, " << total << " labelled tournaments, minimum "
                  << minimum << " possible endpoints.\n";
    }
}
