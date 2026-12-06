"""Exact R93 certificates. Run with Python 3 beside the R92 directory."""
import sys
from pathlib import Path
from itertools import combinations
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '92'))
import verify92 as v

def profile(f):
    a,b=v.pools(f)
    return min(10, 5+len(a), 5+len(b), len(a|b))

def moves(f,indices):
    for i in indices:
        for w in sorted(v.V-set(f)):
            g=f.copy()
            g[i]=w
            if v.spine(g):
                yield i,w,g

def inspect_r92():
    h=[13,6,22,17,39,18,21,15,16,14,1,23]
    for i,fail,win in [(0,12,7),(11,20,0)]:
        bad=[]
        for _,w,g in moves(h,[i]):
            F=(v.V-set(h)-{w})|{h[i]}
            A=F & v.rows[g[0]]
            B=F & v.rev[g[-1]]
            assert (A,B)==v.pools(g)
            if not v.extends(g):
                bad.append(w)
            if w in (fail,win):print('R92',i,w,v.sig(g))
        assert bad==[fail]

def install_host():
    v.sizes=(4,4,3,3,4,3,21)
    v.labels=[(i,k) for i,n in enumerate(v.sizes) for k in range(n)]
    v.rows=[{y for y in v.V if v.arc(x,y)} for x in range(42)]
    v.rev=[{y for y in v.V if v.arc(y,x)} for x in range(42)]

def partitions(h):
    A,B=v.pools(h)
    N=v.V-set(h)-A-B
    U=v.rows[h[0]] | v.rev[h[-1]]
    eq=[]
    for i in range(1,11):
        if h[i] not in U:continue
        edges=v.rev if i%2 else v.rows
        X=N & edges[h[i-1]]
        Y=N & edges[h[i+1]]
        assert not X & Y
        if X|Y==N:eq.append((i,len(X),len(Y)))
    print('Equality positions (index, left, right):',eq)
    return eq

def check(h):
    assert v.spine(h) and v.sig(h)==(5,5,9)
    for name,indices in [('internal',range(1,11)),('left',[0]),('right',[11])]:
        legal=list(moves(h,indices))
        print('R93',name,'legal',len(legal),'improving',sum(v.extends(g) for _,_,g in legal))
        assert all(not v.extends(g) for _,_,g in legal)
    partitions(h)
    for first,second in [(range(1,11),[0,11]),([0,11],range(1,11))]:
        solutions=[]
        for i,w,g in moves(h,first):
            if profile(g)!=9:continue
            for j,z,k in moves(g,second):
                if v.extends(k):
                    A,B=v.pools(k)
                    assert any(len(B-set(sub))>=5 for sub in combinations(A,5))
                    solutions.append((i,w,j,z,v.sig(g),v.sig(k)))
        expected = (25,22) if first == range(1,11) else (12,5)
        via_freed_site = sum(z==h[i] for i,w,j,z,_,_ in solutions)
        assert (len(solutions),via_freed_site)==expected
        print('Two-step paths, via freed site, first witness:',len(solutions),via_freed_site,solutions[:1])
if __name__=='__main__':
    inspect_r92()
    install_host()
    v.residual()
    check([13,5,18,12,1,19,10,20,2,0,17,9])
