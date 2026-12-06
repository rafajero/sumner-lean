"""Recheck the transversal margins, automorphism classes and decisive pair cases."""
from pairs96 import search
from tens96 import BASE
from verify96 import *
def main():
    catalog=list(map(int,run(sys.argv[1],R).split()))
    # Stable colors are automorphism invariants; all small vertices become singletons.
    colors=[0]*42
    while True:
        classes=[q.mask(i for i,v in enumerate(colors) if v==c) for c in sorted(set(colors))]
        keys=[(colors[i],tuple((row&b).bit_count() for b in classes)) for i,row in enumerate(R)]
        order={k:j for j,k in enumerate(dict.fromkeys(keys))}
        new=[order[k] for k in keys]
        if colors==new:break
        colors=new
    assert all(colors.count(colors[x])==1 for x in range(21))
    assert all(z < 1<<21 for z in catalog)
    anchors=q.mask([5,8,13,18])
    blocks=list(map(q.mask,([1,2],[4,6,7],[14,15,16],[19,20])))
    score=Counter()
    for x in q.bits(q.V^anchors):
        fixed=(R[x]&anchors).bit_count()
        forced=sum((b&~(1<<x)&~R[x])==0 for b in blocks)
        assert fixed+forced>=4
        score[fixed,forced]+=1
    print('score (anchor,forced)',score)
    for es,mult,state in search(catalog):
        if state!='blocked':continue
        assert all(max(e)<21 for e in es)
        print('paired',es,mult,run(sys.argv[2],changed(es),[-1]).strip())
    r=changed(BASE)
    for sign in [False,True]:
        rows=[q.V^m^(1<<i) for i,m in enumerate(r)] if sign else r
        assert not run(sys.argv[1],rows).strip()
    print(run(sys.argv[3],r).strip())
    for rowset in [r,[q.V^m^(1<<i) for i,m in enumerate(r)]]:
        adj=[set(q.bits(m)) for m in rowset]
        assert all(q.v.reaches(q.v.V-{x},adj) for x in q.v.V)
    assert any(m.bit_count() not in (20,21) for m in r)
    print('both signs, 8-subsets independently excluded; deletion and nonregularity checked')
if __name__=='__main__':main()
