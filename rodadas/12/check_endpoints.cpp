// Enumerate labelled tournaments directly from their edge masks.
#include <array>
#include <iostream>
#include <stdexcept>

void check(int n, int k, int expected) {
    unsigned tournament_count = 1u << (n * (n - 1) / 2);
    unsigned vertices = (1u << n) - 1;
    int minimum = n;
    for (unsigned mask = 0; mask < tournament_count; ++mask) {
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
                for (int g = 0; g < n; ++g) {
                    if (g == c || !(out[p] & (1u << g))) continue;
                    unsigned free = vertices & ~((1u << p) | (1u << c) | (1u << g));
                    // Inward and outward candidate sets are disjoint.
                    if ((free & ~out[c]) && __builtin_popcount(free & out[c]) >= k)
                        possible |= 1u << g;
                }
            }
        }
        int count = __builtin_popcount(possible);
        if (count < minimum) minimum = count;
    }
    if (minimum != expected) throw std::runtime_error("unexpected endpoint minimum");
    std::cout << "n=" << n << ", outward=" << k << ", hosts=" << tournament_count
              << ", minimum endpoints=" << minimum << '\n';
}
int main() {
    check(4, 0, 1);
    check(5, 0, 4);
    check(5, 1, 2);
    check(6, 1, 5);
    check(7, 2, 4);
}
