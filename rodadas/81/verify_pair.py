"""Independent checks on the movable terminal pairs of the round-77 tree."""
from ast import literal_eval
from itertools import combinations, permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"80"))
from verify_directions import ARCS, CORE, INNER, OUT, PARENTS, SITES, NAMES, make, orient, choices, robust, solve_leaves, matching, tournament

C = {0,1,7,8,9,10,11}
FIVE = {0,1,9,10,11}
FIXED = {2,3,4,5,6}
EXT = set(range(12,32))
MOVING = (0,1,7,8)


def host():
    g=tournament()
    # With the five central labels fixed, both candidate neighbours enter C.
    for root in (2,6):
        choices(g,root,C,C|EXT)
    for v in EXT:
        for a in C:
            orient(g,v,a)
    order=(1,0,9,10,11)
    for i,a in enumerate(order):
        for d in (1,2):
            orient(g,a,order[(i+d)%5])
    for a in FIVE:
        orient(g,8,a)
    orient(g,7,8)
    orient(g,2,8)
    # Two separate passages from C to the large exterior guarantee robustness.
    for a in C:
        orient(g,4,a)
        orient(g,a,3)
        orient(g,a,5)
    for v in EXT:
        orient(g,3,v)
        orient(g,5,v)
    orient(g,12,3)
    assert all(v in g[u] for u,v in INNER)
    assert all((v in g[u])!=(u in g[v]) for u,v in combinations(range(32),2))
    assert all(v not in g[v] for v in SITES)
    return g


def rows(g,f,skip=None):
    free=SITES-{x for i,x in enumerate(f) if i!=skip}
    return [{v for v in free if (v in g[f[p]] if d else f[p] in g[v])} for p,d in zip(PARENTS,OUT)]


def options(g, q, r):
    kept=set(CORE)-{q,r}
    room=SITES-kept
    for z in sorted(room):
        f=list(CORE)
        f[q]=z
        provisional=rows(g,f,r)
        legal=[]
        for y in sorted(room-{z}):
            f[r]=y
            if all(f[j] in g[f[i]] for i,j in INNER):
                actual=rows(g,f)
                assert actual==[a-{y} for a in provisional]
                legal.append((y,matching(actual)))
        if legal:
            yield z,provisional,legal


def max_def(rows):
    n=len(rows)
    subs=[set() for _ in range(1<<n)]
    best=-1
    U=0
    for mask in range(1<<n):
        if mask:
            bit=mask & -mask
            subs[mask]=subs[mask^bit]|rows[bit.bit_length()-1]
        d=mask.bit_count()-len(subs[mask])
        if d>best:
            best,U=d,mask
        elif d==best:
            U|=mask
    assert U.bit_count()-len(subs[U]) == best
    return n-best,U,subs[U]


def full_three(g):
    keep=set(CORE[3:])
    for u in sorted(SITES-keep):
        if 3 not in g[u]: continue
        for y in sorted((SITES-keep-{u}) & g[u]):
            for z in sorted((SITES-keep-{u,y}) & g[y]):
                f=(z,y,u,*CORE[3:])
                s=solve_leaves(rows(g,f))
                if s:
                    h=f+s
                    assert len(set(h))==17 and all(h[j] in g[h[i]] for i,j in ARCS)
                    return h
    raise AssertionError('three-vertex witness unavailable')


def four(g):
    total=success=0
    ranks={}
    for x,y,v,z in permutations(sorted(C),4):
        f=(x,y,2,3,4,5,6,v,z)
        if not all(f[j] in g[f[i]] for i,j in INNER): continue
        total+=1
        rank=matching(rows(g,f))
        ranks[rank]=ranks.get(rank,0)+1
        success+=rank==8
    # Completeness of the range C follows from the two forced arcs at each end.
    assert not any(v in g[a] for a in (2,6,*C) for v in EXT)
    assert success==0 and (total,ranks)==(210,{7:74,6:104,5:32})
    return total,ranks


def run():
    hard=host()
    robust(hard)
    source=Path(__file__).with_name('Sumner_SevenSiteHost.lean').read_text()
    encoded=literal_eval(source.split('def hostRows : List ℕ := ',1)[1].splitlines()[0])
    assert encoded==[sum(1<<v for v in row) for row in hard]
    assert matching(rows(hard,CORE))==7
    singles=[]
    for i in CORE:
        legal=0
        for v in SITES-set(CORE):
            f=list(CORE)
            f[i]=v
            if all(f[b] in hard[f[a]] for a,b in INNER):
                legal+=1
                assert matching(rows(hard,f))<=7
        singles.append(legal)
    assert singles==[1,1,3,0,19,0,0,0,3]
    print('Single core moves: all',sum(singles),'nonidentity legal choices fail to reach eight.')
    for name,g in [(n,make(n)) for n in NAMES]+[('seven-site obstruction',hard)]:
        counts=[]
        for q,r in ((0,1),(8,7)):
            total=wins=provisional8=0
            for z,provisional,legal in options(g,q,r):
                rank,group,critical=max_def(provisional)
                assert matching(provisional)==rank
                assert all(matching([s-{v} for s in provisional])==rank-int(v in critical) for v in SITES)
                assert all(actual==rank-int(y in critical) for y,actual in legal)
                total+=len(legal)
                wins+=sum(actual==8 for _,actual in legal)
                provisional8+=rank==8
                if name=='seven-site obstruction' and q==0:
                    assert z in FIVE and rank==8 and len(legal)==2
                    assert group==99 and critical==FIVE-{z}
                    assert all(y in critical and actual==7 for y,actual in legal)
            counts.append((total,wins,provisional8))
        print(name, 'legal pairs, complete pairs, provisional full parent sites (0 then 8):',counts)
        if name=='seven-site obstruction': assert counts[0]==(10,0,5) and counts[1][1]==0
    print('All four terminal images movable, legal placements and histogram',four(hard))
    f=full_three(hard)
    assert [i for i in CORE if f[i]!=i]==[1,2]
    assert list(f)==literal_eval(source.split('def copy (i : Fin 17) : Fin 32 := (',1)[1].split(' : List',1)[0])
    print('Complete copy with exactly core labels 1 and 2 moved:',f)

if __name__=='__main__':
    run()
