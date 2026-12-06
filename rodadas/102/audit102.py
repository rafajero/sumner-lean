"""Independent cost-24 enumeration and full subset checks for hard orientations."""
from three102 import *
from collections import Counter
def classify_again():
    a,b=classes()
    tri=[s for s in choices if s.bit_count()==3]
    four=[s for s in choices if s.bit_count()==4]
    found=set()
    for n,m in [(0,8),(3,4),(6,0)]:
        for u in combinations(tri,n):
            rem=set(reserves)-set().union(*(kill[s] for s in u))
            if any(z.bit_count()==6 for z in rem):continue
            allowed=[s for s in four if all(s&t for t in u) and rem&kill[s]]
            for v in combinations(allowed,m):
                t=tuple(sorted(u+v))
                if all(x&y for x,y in combinations(t,2)) and not rem-set().union(*(kill[s] for s in v)):found.add(t)
    assert found==a
    return b
def audit():
    reps=classify_again()
    hist=Counter()
    for t in reps:
        assert len(t)==7
        b=one(t);l=two(t,b)
        assert not three(t,l)
        hist['one fails']+=b.bit_count();hist['two fail']+=l.bit_count()
        # Verify all worst-case matrices and both sides of the one-site boundary.
        sample=set()
        for m in [b,allbits^b,b^l]:
            if m:sample.add((m&-m).bit_length()-1)
        while l:
            i=(l&-l).bit_length()-1;sample.add(i);l^=1<<i
        for i in sample:
            ws=explicit(t,i)
            k=min(k for _,k,_ in ws)
            assert (k>1)==bool(b>>i&1)
            if k>2:
                hist['direct three']+=1
                assert any(j==6 and h==3 for j,h,_ in ws)
            assert any(j//2<=j-h and h<=3 for j,h,_ in ws)
    assert hist['direct three']==hist['two fail']==35
    print('direct audit',dict(hist))
if __name__=='__main__':audit()
