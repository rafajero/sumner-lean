// Independent check of all 2-, 4- and 6-subsets, without module compression.
#include <array>
#include <cstdint>
#include <iostream>
using Mask = std::uint64_t;
int main() {
    std::array<Mask,42> rows;
    for (auto& row : rows) if (!(std::cin >> row)) return 2;
    const Mask limit = Mask(1) << 42;
    for (int j=1; j<=3; ++j) {
        unsigned tested=0;
        for (Mask z=(Mask(1)<<(2*j))-1; z<limit;) {
            bool out=true, in=true;
            for (int x=0; x<42 && (out || in); ++x) {
                if ((z>>x)&1) continue;
                int n=__builtin_popcountll(rows[x]&z);
                out &= n>=j;
                in &= 2*j-n>=j;
            }
            if (out || in) return 1;
            ++tested;
            Mask low=z&-z, next=z+low;
            z=next+(((next^z)/low)>>2);
        }
        std::cout << "Size " << 2*j << ": excluded both signs on " << tested << " subsets.\n";
    }
}
