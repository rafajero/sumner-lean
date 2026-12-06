"""Run beside rounds 92–94. Each flip is applied to a fresh copy."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import sys, subprocess
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'94'))
import verify94 as q
v=q.v
H=tuple(q.H)
M=q.install_masks('deepHost')
V=(1<<42)-1
Z=(0,5,10,18)
def mask(xs): return sum(1<<x for x in xs)
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def sig(R,h):
    f=V^mask(h)
    a=R[h[0]]&f
    b=~R[h[-1]]&f
    return a.bit_count(),b.bit_count(),(a|b).bit_count()
def destinations(R,h,i):
    m=V^mask(h)
    for k in (i-1,i+1):
        if 0<=k<12: m &= ~R[h[k]] if i%2 else R[h[k]]
    return m
def children(R,h):
    for i in range(12):
        for w in bits(destinations(R,h,i)):
            yield h[:i]+(w,)+h[i+1:]
def classify(R):
    if not all((R[H[i+1]]>>H[i]&1) == (i%2==0) for i in range(11)):return 'core lost'
    if sig(R,H)!=(5,5,9):return 'profile changed'
    first=set(children(R,H))
    def full(h):
        a,b,u=sig(R,h)
        return min(a,b)>=5 and u>=10
    if any(map(full,first)):return 'repair 1'
    if any(full(g) for h in first for g in children(R,h)):return 'repair 2'
    return 'blocked'
def flip(es):
    R=M.copy()
    for x,y in es:R[x]^=1<<y;R[y]^=1<<x
    return R
def reserves(R,giant):
    result=subprocess.check_output([sys.argv[1],str(giant)],input=' '.join(map(str,R)),text=True)
    return result.strip()
def chain_data(R):
    """Keep each candidate mask and all six rows before spending its site."""
    out={}
    for i in range(1,11):
        for j in (0,11):
            f=V^mask(H); t,p=H[i],H[j]
            def rows(f,a,b):
                l=R[a]&f; r=(V^R[b]^(1<<b))&f
                return (l,r,l|r)
            final=list(H);final[j]=t
            S=rows(f|1<<t,H[0],H[-1])+rows(f|1<<p,final[0],final[-1])
            C=mask(w for w in bits(destinations(R,H,i))
                   if destinations(R,H[:i]+(w,)+H[i+1:],j)>>t&1)
            quotas=(4,4,9,5,5,10)
            feasible=all(m.bit_count()>=k for m,k in zip(S,quotas))
            tight=tuple(m for m,k in zip(S,quotas) if m.bit_count()==k)
            out[i,j]=(C,feasible,tight,S)
    return out

def main():
    crit=[(x,y) for x in range(42) if x not in Z and (M[x]&mask(Z)).bit_count()==2 for y in Z if M[x]>>y&1]
    # The last 21 sites form a cyclic tournament with constant external rows.
    rot=lambda i: i if i<21 else 21+(i-20)%21
    assert all((M[x]>>y&1)==(M[rot(x)]>>rot(y)&1) for x in range(42) for y in range(42))
    cache={}
    for x,y in crit:
        e=min(21,x),y
        if e not in cache:
            R=flip([e]);cache[e]=classify(R),reserves(R,21 if e[0]==21 else -1)
    print('single flips',Counter(cache[min(x,21),y] for x,y in crit))
    print('single representatives',cache)
    data=chain_data(M)
    for e in cache:
        R=flip([e]); altered=chain_data(R)
        changed=[k for k in data if data[k]!=altered[k]]
        print('arc and changed chain records',e,changed)
    R=flip([(1,5)])
    def viable(R):return {k:d for k,d in chain_data(R).items() if d[0] and d[1]}
    assert viable(R)==viable(M)
    out=[set(bits(m)) for m in R]
    inc=[set(bits(V^m^1<<x)) for x,m in enumerate(R)]
    assert all(v.reaches(v.V-{x},out) and v.reaches(v.V-{x},inc) for x in v.V)
    layer=set(children(R,H))
    layer2={g for h in layer for g in children(R,h)}-layer-{H}
    print('selected example: distinct spines at exact distances 1 and 2',len(layer),len(layer2))
    C=set()
    for i in range(1,11):
        for j in (0,11):
            t,p=H[i],H[j];F=v.V-set(H); g=list(H);g[j]=t
            rows=q.lines(F|{t},H[0],H[-1])+q.lines(F|{p},g[0],g[-1])
            quotas=(4,4,9,5,5,10)
            legal=set()
            for w in bits(destinations(M,H,i)):
                h=list(H);h[i]=w
                if destinations(M,h,j)>>t&1:legal.add(w)
            C.update(legal)
            tight=[l for l,k in zip(rows,quotas) if len(l)==k]
            ok=all(len(l)>=k for l,k in zip(rows,quotas))
            assert not ok or legal<=set().union(*tight)
            if legal:print('chain',i,j,'candidates',sorted(legal),'row sizes',[len(l) for l in rows], 'quota feasible',ok)
    partial=[];complete=[]
    for z in combinations(range(42),4):
        m=mask(z)
        def covers(x):return x in z or (M[x]&m).bit_count()>=2
        if all(map(covers,C)):
            partial.append(z)
            if all(map(covers,range(42))):complete.append(z)
    print('chain destinations',sorted(C),'quadruples',len(partial),len(complete),complete[:20])
    pairs=Counter()
    for es in combinations([e for e in crit if e[0]<21],2):
        R=flip(es);s=classify(R)
        if s=='blocked':
            s+=' '+reserves(R,-1)
            if s=='blocked -':print('RESIDUAL CANDIDATE',es)
        pairs[s]+=1
    print('small pairs',pairs)
if __name__=='__main__':main()
