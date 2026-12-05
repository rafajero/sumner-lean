"""Use the leaf-removal criterion at any eligible vertex of a finite target."""
from screen import *
from leaf_catalog import merged

def options(T,M):
    n=len(T[0]);e=M-(2*n-3)
    if e<0:return
    for p in T[0]:
      for b in (True,False):
        G=T if b else graph(T[0],[(v,u) for u,v in T[1]])
        left,right=split_at(G,p)
        if not left or not right or any(len(c[0])!=1 for c in left):continue
        pieces=[c for c in right if len(c[0])>1]
        if not pieces or any(len(c[0])>15 for c in pieces):continue
        whole=merged(pieces);F=normalized(whole);f=len(F[0]);B=bound(F)
        roots=[i for i,z in enumerate(whole[0]) if (p,z) in G[1]]
        opposite=sorted(c[0][0] for c in left)
        same=sorted(c[0][0] for c in right if len(c[0])==1)
        a,t=len(opposite),len(same)
        if B>f+t and B+1>f+a+len(roots)+2*t+e:continue
        yield p,b,whole[0],F,roots,opposite,same,B

@cache
def structural(T,M,depth=2):
    if not depth:return None
    for p,b,labels,F,roots,opposite,same,B in options(T,M):
        f=len(labels);t=len(same);n=len(T[0]);e=M-(2*n-3)
        base=(p,b,labels,F,tuple(roots),tuple(opposite),tuple(same),B)
        if B<=f+t:return base,None
        H=pruned(F,roots,t);N=2*(f+t)+e
        if len(H[0])<=13 and bound(H)<=N:return base,('bound',)
        for cap in (12,13,14,15):
            if quick(H,N,cap)[0]:return base,('quick',cap)
            if cap>=len(H[0])-1:break
        sub=structural(H,N,depth-1)
        if sub:return base,('nested',sub)
    return None
