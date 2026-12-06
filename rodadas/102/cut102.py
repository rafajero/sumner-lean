"""Exact classification and orientation certificates at cut 24."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'101'))
from seven101 import rows,reserves,choices,kill,mask
old=(69,22,44,15,51,99,89)
def classes():
    hits=set()
    def visit(rem,possible,budget,path):
        if not rem:
            assert budget==0
            hits.add(tuple(sorted(path)));return
        valid={s for s in possible if kill[s]&rem and 7-s.bit_count()<=budget}
        z=min(rem,key=lambda v:sum(v in kill[s] for s in valid))
        for s in sorted(x for x in valid if z in kill[x]):
            valid.remove(s)
            visit(rem-kill[s],{t for t in valid if t&s},budget+s.bit_count()-7,path+[s])
    visit(set(reserves),set(choices),24,[])
    def orbit(t):
        return {tuple(sorted(mask((a*i+b)%7 for i in range(7) if s>>i&1) for s in t))
                for a in [1,2,4] for b in range(7)}
    reps={min(orbit(t)) for t in hits}
    assert set.union(*(orbit(t) for t in reps))==hits
    return hits,sorted(reps)
def candidates(types):
    for j in (2,3):
        for p in range(128):
            if p.bit_count()!=2*j-1:continue
            for w,s in enumerate(types):
                if any((not p>>i&1) and (rows[i]&p).bit_count()+int(not (s>>i&1))<j for i in range(7)):continue
                counts=[(p&t).bit_count() for t in types]
                if any(i!=w and c+1<j for i,c in enumerate(counts)):continue
                yield j,p,w,tuple(i for i,c in enumerate(counts) if i!=w and c<j)
if __name__=='__main__':
    hits,reps=classes()
    print('classes',len(hits),len(reps),'old',tuple(sorted(old)) in hits)
    for t in [old,*reps]:
        cs=list(candidates(t))
        print(t,Counter((j,len(need)) for j,p,w,need in cs),'unconditional',[(j,p,w) for j,p,w,need in cs if not need][:3])
