"""Chain criterion and exhaustive local searches. Run next to R92 and R93."""
from pathlib import Path
import sys
from itertools import product
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'93'))
import verify93 as r
v=r.v
H=[13,5,18,12,1,19,10,20,2,0,17,9]

def lines(F,p,q):
    A=F & v.rows[p]
    B=F & v.rev[q]
    return [A,B,A|B]

def chain(h,i,j):
    F=v.V-set(h)
    t,p=h[i],h[j]
    final=h.copy()
    final[j]=t
    rows=lines(F|{t},h[0],h[11])+lines(F|{p},final[0],final[11])
    quotas=(4,4,9,5,5,10)
    # Both stages must preserve all arcs, including the shared arc when adjacent.
    legal=set()
    for w in F:
        g=h.copy();g[i]=w
        k=g.copy();k[j]=t
        if v.spine(g) and v.spine(k):legal.add(w)
    if any(len(S)<q for S,q in zip(rows,quotas)):return set()
    forbidden=set().union(*(S for S,q in zip(rows,quotas) if len(S)==q))
    return legal-forbidden

def inspect():
    r.install_host()
    found=[]
    for i,w,g in r.moves(H,range(1,11)):
        if r.profile(g)<9:continue
        for j,z,k in r.moves(g,[0,11]):
            if v.extends(k):found.append((i,w,j,z))
    for i,j in product(range(1,11),[0,11]):
        good=chain(H,i,j)
        assert good=={w for ii,w,jj,z in found if (ii,jj,z)==(i,j,H[i])}
        if good:print('chain',i,H[i],j,sorted(good))
    other=[m for m in found if m[3]!=H[m[0]]]
    print('other',other)
    assert len(found)==25 and len(other)==3
if __name__=='__main__':inspect()

def install_masks(name):
    import json, re
    source=Path(__file__).with_name('Sumner_Cert94.lean').read_text()
    masks=json.loads(re.search(r'^def '+name+r' : Rows := (\[.*\])$',source,re.M)[1])
    v.rows=[{y for y in v.V if mask>>y&1} for mask in masks]
    v.rev=[{y for y in v.V if x in v.rows[y]} for x in v.V]
    v.arc=lambda x,y:y in v.rows[x]
    assert all(not v.arc(x,x) for x in v.V)
    assert all(v.arc(x,y)!=v.arc(y,x) for x,y in product(v.V,v.V) if x!=y)
    assert all(v.reaches(v.V-{x},v.rows) and v.reaches(v.V-{x},v.rev) for x in v.V)
    return masks

def radius(h):
    assert v.spine(h) and v.sig(h)==(5,5,9)
    seen={tuple(h)}
    layer=[h]
    for d in (1,2):
        new={tuple(g) for f in layer for _,_,g in r.moves(f,range(12))}-seen
        layer=list(map(list,new))
        seen.update(new)
        print('Distance, distinct spines, extensible:',d,len(layer),sum(map(v.extends,layer)))

def certificates():
    from subprocess import run
    # Auxiliary host: direct positive uniform reserve.
    install_masks('deepHost')
    Z={0,5,10,18}
    assert all(len(v.rows[x]&Z)>=2 for x in v.V-Z)
    radius(H)
    g=H.copy()
    for i,w in [(0,6),(1,14),(0,15)]:
        g[i]=w
        assert v.spine(g)
        print('Auxiliary intermediate/final:',v.sig(g))
    assert v.extends(g)
    # Genuine residual host with two consecutive nontrivial equalities.
    masks=install_masks('splitHost')
    eq=r.partitions(H)
    assert (4,1,20) in eq and (5,20,1) in eq
    for i in (4,5):
        assert H[i] in v.rows[H[0]] | v.rev[H[-1]]
    assert all(not v.extends(g) for _,_,g in r.moves(H,range(12)))
    radius(H)
    if len(sys.argv)>1:
        run([sys.argv[1],'40'],input=' '.join(map(str,masks)),text=True,check=True)
if __name__=='__main__':certificates()
