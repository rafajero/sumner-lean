"""R97 enumeration. See README for inputs."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'96'))
from tens96 import BASE,catalog10,signed_critical
from verify96 import q,changed,run
from itertools import combinations,product
from collections import Counter,defaultdict
from functools import reduce,lru_cache
from operator import and_
R=changed(BASE)
def main():
    entries=catalog10(sys.argv[1],BASE)
    incoming=[z for s,z in entries if s]
    K=reduce(and_,incoming)
    print('incoming core',list(q.bits(K)))
    ks=Counter()
    for z in incoming:
        arcs=signed_critical(R,z,1,5);ks.update(arcs)
        print('incoming variable',list(q.bits(z^K)),'tight outsiders',sorted(set(x for _,x in arcs)))
    print('kill all six',sorted(e for e,c in ks.items() if c==6))
    S=(1<<21)-1
    bases=Counter(z&S for s,z in entries if not s and z>>21)
    assert len(bases)==12 and set(bases.values())=={21}
    print('12 module orbit bases', [list(q.bits(z)) for z in bases])
    fixed=q.mask([0,8,13,19,20])
    groups=[([2,3],1),([4,6,7],2),([14,15],1),(range(21,42),1)]
    family={fixed|q.mask(v for sub in parts for v in sub)
            for parts in product(*(list(combinations(pool,k)) for pool,k in groups))}
    assert family=={z for s,z in entries if not s and z>>21}
    low=Counter()
    for x in q.bits(q.V^fixed):
        minimum=(R[x]&fixed).bit_count()
        for pool,k in groups:
            # Each admissible choice avoids x and selects k distinct sites.
            bad=sum(y!=x and not (R[x]>>y&1) for y in pool)
            minimum+=max(0,k-bad)
        low[minimum]+=1
    assert min(low)>=5
    print('forced scores for 252 outgoing reserves',low)
    small=[z for s,z in entries if not s and not z>>21]
    print('61 small outgoing masks',small)
    print('maximum single losses',max(Counter(e for s,z in entries
          for e in signed_critical(R,z,s,5)).values()))
    open(sys.argv[2],'w').write(' '.join(map(str,R))+'\n'+'\n'.join(f'{s} {z}' for s,z in entries)+'\n')
if __name__=='__main__':main()
