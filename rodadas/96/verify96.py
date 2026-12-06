from pathlib import Path
import sys
from collections import Counter
from itertools import combinations
import subprocess
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'95'))
import verify95 as q
R=q.flip([(1,5)])
Z=q.mask([0,2,6,8,11,16,19,20])
def margin(r,z):
    return {x:(r[x]&z).bit_count() for x in range(42) if not (z>>x)&1}
def critical(r,z):
    return {(x,y) for x,n in margin(r,z).items() if n==4 for y in q.bits(r[x]&z)}
def changed(es):return q.flip([(1,5),*es])
def run(exe,r,args=()):
    return subprocess.check_output([exe,*map(str,args)],input=' '.join(map(str,r)),text=True)
def main():
    m=margin(R,Z)
    print('exterior scores',m)
    es=critical(R,Z)
    print('critical',len(es),'score histogram',Counter(m.values()))
    catalog=list(map(int,run(sys.argv[1],R).split()))
    assert Z in catalog
    common=q.V
    for z in catalog:common &= z
    print('outgoing catalog',len(catalog),'common',list(q.bits(common)))
    print('giant occupancy',Counter((z>>21).bit_count() for z in catalog))
    print('all masks',catalog)
    dangers={z:critical(R,z) for z in catalog}
    ranks=sorted(es,key=lambda e:-sum(e in d for d in dangers.values()))
    cache={}; singles=Counter()
    for x,y in ranks:
        e=min(21,x),y
        if e not in cache:
            r=changed([e])
            cache[e]=(q.classify(r),run(sys.argv[2],r,[21 if x>=21 else -1]).split())
        state,cats=cache[e]
        survives=sum((x,y) not in d for d in dangers.values())
        singles[state]+=1
        print('single',x,y,'old surviving',survives,state,*cats)
    print('single summary',singles)
    return catalog,dangers
if __name__=='__main__':main()
