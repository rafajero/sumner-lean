from cut102 import *
from functools import lru_cache
from itertools import product
pairs=list(combinations(range(7),2))
count=1<<len(pairs)
allbits=(1<<count)-1
@lru_cache(None)
def arc(i,j):
    if i>j:return allbits^arc(j,i)
    e=pairs.index((i,j))
    if e<3:return int.from_bytes(bytes([sum(1<<k for k in range(8) if k>>e&1)])*(count//8),'little')
    unit=(1<<e)//8
    return int.from_bytes((bytes(unit)+b'\xff'*unit)*(count//(16*unit)),'little')
def one(t):
    covered=0
    for j,p,w,need in candidates(t):
        live=allbits
        for x in need:live &= arc(x,w)
        covered |=live
    return allbits^covered
def two(t,bad):
    for j in (2,3):
        for b,c in pairs:
            for p in range(128):
                if p.bit_count()!=2*j-2:continue
                if any(not p>>i&1 and (rows[i]&p).bit_count()+int(not t[b]>>i&1)+int(not t[c]>>i&1)<j for i in range(7)):continue
                live=bad
                for x,s in enumerate(t):
                    if x in (b,c):continue
                    deficit=j-(p&s).bit_count()
                    if deficit==1:live &= arc(x,b)|arc(x,c)
                    if deficit==2:live &= arc(x,b)&arc(x,c)
                    if deficit>2:live=0;break
                bad ^=live
                if not bad:return 0
    return bad
def matrix(t,o):
    r=[rows[i]|mask(7+w for w,s in enumerate(t) if not s>>i&1) for i in range(7)]+list(t)
    for k,(i,j) in enumerate(pairs):
        x,y=(i,j) if o>>k&1 else (j,i)
        r[x+7]|=1<<(y+7)
    return r
def explicit(t,o):
    r=matrix(t,o)
    assert all((r[x]&r[y]&127) for x,y in combinations(range(14),2))
    return [(z.bit_count(),(z>>7).bit_count(),z) for z in range(1<<14) if z.bit_count() in (4,6)
            and all(z>>x&1 or 2*(u&z).bit_count()>=z.bit_count() for x,u in enumerate(r))]
if __name__=='__main__':
    hits,reps=classes()
    oldbad=one(old)
    print('old bad',oldbad.bit_count(),flush=True)
    if oldbad:
        o=(oldbad&-oldbad).bit_length()-1;print('old example',o,sorted(explicit(old,o),key=lambda x:x[1])[:4],flush=True)
    for t in reps:
        bad=one(t);left=two(t,bad) if bad else 0
        print(*t,bad.bit_count(),left.bit_count(),flush=True)
