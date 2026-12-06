// Enumerate all outgoing reserves of eight, without symmetry assumptions.
#include <array>
#include <cstdint>
#include <iostream>
using Mask=std::uint64_t;
int main() {
    std::array<Mask,42> rows;
    for(auto &r:rows) if(!(std::cin>>r)) return 2;
    for(Mask z=255; z<(Mask(1)<<42);) {
        bool valid=true;
        for(int x=0;x<42 && valid;++x)
            if(!(z&(Mask(1)<<x))) valid=__builtin_popcountll(rows[x]&z)>=4;
        if(valid) std::cout<<z<<'\n';
        Mask low=z&-z, next=z+low;
        z=next+(((next^z)/low)>>2);
    }
}
