from verify96 import *
from collections import defaultdict
BASE=[(0,5),(1,16)]
def signed_critical(r,z,sign,j):
    result=set()
    for x in q.bits(q.V^z):
        neighbors=(~r[x] if sign else r[x])&z
        if neighbors.bit_count()==j:
            result.update((y,x) if sign else (x,y) for y in q.bits(neighbors))
    return result
def catalog10(exe,es):
    return [tuple(map(int,l.split())) for l in run(exe,changed(es),[5]).splitlines()]
def main():
    es=BASE if len(sys.argv)<4 else [(0,5),(14,16)]
    r=changed(es)
    entries=catalog10(sys.argv[1],es)
    print('ten counts',Counter((s,(z>>21).bit_count()) for s,z in entries))
    kills=defaultdict(int)
    for i,(s,z) in enumerate(entries):
        for e in signed_critical(r,z,s,5):kills[e]|=1<<i
    size=len(entries);full=(1<<size)-1
    print('single maximum losses',max(v.bit_count() for v in kills.values()),'of',size)
    # A pair may kill a slack row via two losses at the same vertex.
    def survives(z,s,rows,ends):
        return all(z>>x&1 or (((~rows[x] if s else rows[x])&z).bit_count()>=5) for x in ends)
    arcs=sorted(e for e in kills if max(e)<21)
    best=(size,None);zero=[]
    for e,f in combinations(arcs,2):
        # With four distinct endpoints, every loss already occurs in a single flip.
        if len(set(e+f))==4:
            remaining=size-(kills[e]|kills[f]).bit_count()
        else:
            rows=changed(es+[e,f])
            remaining=sum(survives(z,s,rows,set(e+f)) for s,z in entries)
        if remaining<best[0]:best=(remaining,(e,f))
        if remaining==0:zero.append((e,f))
    print('ten pair screen',len(arcs),len(arcs)*(len(arcs)-1)//2,'minimum',best,'zero',len(zero))
    for extra in zero:
        rr=changed(es+list(extra))
        if q.classify(rr)=='blocked': print('blocked ten candidate',extra,run(sys.argv[2],rr,[-1]))
if __name__=='__main__':main()
