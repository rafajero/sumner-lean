"""Independent lower bound by packing four-site candidate reserves."""
from seven101 import *
from collections import Counter
def certificates():
    triples=[s for s in choices if s.bit_count()==3]
    fours=[s for s in choices if s.bit_count()==4]
    for s in choices:
        if s.bit_count()>=5:assert not kill[s]
    result=[];hist=Counter()
    for m in range(128):
        chosen=[t for i,t in enumerate(triples) if m>>i&1]
        rem=set(reserves)-set().union(*(kill[t] for t in chosen))
        if any(z.bit_count()==6 for z in rem):
            assert all(not any(z.bit_count()==6 for z in kill[s]) for s in fours)
            result.append(0);continue
        allowed=[s for s in fours if all(s&t for t in chosen)]
        need=max(0,(24-4*len(chosen)+2)//3)
        pack=next(vs for vs in combinations(sorted(rem),need) if all(len(set(vs)&kill[s])<=1 for s in allowed))
        result.append(mask(reserves.index(z) for z in pack));hist[len(chosen),len(pack)]+=1
    return triples,result,hist
if __name__=='__main__':
    triples,result,hist=certificates()
    print('packing audit',sorted(hist.items()),'six-site survivor',result.count(0)-sum(n for (k,t),n in hist.items() if t==0))
