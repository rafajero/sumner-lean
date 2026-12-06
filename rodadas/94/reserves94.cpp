// Read 42 adjacency masks; the homogeneous group occupies sites 21..last.
// Its complement has 21 or 22 sites. No sampling is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = std::uint64_t;
using Rows = std::array<Mask,42>;
Mask bit(int i) { return Mask(1) << i; }
int count(Mask m) { return __builtin_popcountll(m); }

bool excludes(const Rows& row,int last) {
    const Mask all = bit(42)-1;
    const int n = last-20;
    const Mask group = (bit(n)-1)<<21;
    const Mask small = all ^ group;
    std::vector<int> outside;
    for (int i=0;i<42;++i) if (small & bit(i)) {
        if ((row[i]&group)!=0 && (row[i]&group)!=group) return false;
        outside.push_back(i);
    }
    for (int i=21;i<=last;++i)
        if ((row[i]&small)!=(row[21]&small)) return false;
    // For each choice size, maximize the minimum internal contribution
    // to an unselected vertex. External contributions are constant there.
    std::array<int,11> best{};
    for (Mask m=0;m<bit(n);++m) {
        int k=count(m);
        if (k>10) continue;
        int low=n;
        for (int i=21;i<=last && low>best[k];++i)
            if (!(m & bit(i-21))) low=std::min(low,count(row[i] & (m<<21)));
        best[k]=std::max(best[k],low);
    }
    for (Mask m=0;m<bit(outside.size());++m) {
        int c=count(m);
        if (c>10) continue;
        Mask z=m & (bit(21)-1);
        if (m & bit(21)) z |= bit(41);
        for (int j=std::max(1,(c+1)/2); j<=5; ++j) {
            int k=2*j-c;
            if (count(row[21]&z)+best[k]<j) continue;
            bool ok=true;
            for (int i:outside)
                if (!(z&bit(i)) && count(row[i]&z)+((row[i]&group)?k:0)<j) {
                    ok=false; break;
                }
            if (ok) return false;
        }
    }
    return true;
}
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    int last=std::stoi(argv[1]);
    if (last!=40 && last!=41) return 2;
    Rows row;
    for (auto& x:row) if (!(std::cin>>x)) return 2;
    for (int sign=0;sign<2;++sign) {
        if (!excludes(row,last)) return 1;
        for (int i=0;i<42;++i) row[i]^=(bit(42)-1)^bit(i);
    }
    std::cout<<"All uniform reserves excluded, both signs, j=1..5.\n";
}
