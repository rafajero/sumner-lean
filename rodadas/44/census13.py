"""Reconstruct the full order-13 screening from the shared-parent and pivot rules."""
import argparse
import csv
import itertools
import subprocess
import sys
import tempfile
from collections import Counter
from functools import cache
from io import StringIO
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / '33'), str(HERE.parent / '36')]
import census_deep as deep
import classify_pivots as pivot


def shapes_at(n):
    deep.UNDIRECTED = (*deep.UNDIRECTED[:13], 1301)
    shapes = [()]
    for order in range(2,n+1):
        shapes = list(deep.next_shapes(shapes,order))
    return shapes


def missed_by_shared(n,shapes,lines):
    representatives={}
    for row in lines.splitlines():
        i,mask=map(int,row.split()); edges=shapes[i]
        arcs=tuple((v,u) if mask & (1<<j) else (u,v) for j,(u,v) in enumerate(edges))
        adj=deep.base.adjacency(n,arcs)
        key=min(deep.base.code(adj,r) for r in deep.centers(adjacent(n,arcs)))
        representatives.setdefault(key,arcs)
    return representatives


def adjacent(n,arcs):
    return deep.underlying(n,arcs)


@cache
def scores(allowed,k):
    """One ordered score witness with a degree outside the semidegree-k band.
    k=-1 disables the band. Landau prefixes and the final sum are exact.
    """
    M=24
    @cache
    def visit(left,start,total,extreme):
        if left==0: return () if total==276 and extreme else None
        for j in range(start,len(allowed)):
            d=allowed[j]; after=total+d; used=M-left+1
            if after+(left-1)*d>276: break
            if after+(left-1)*allowed[-1]<276 or 2*after<used*(used-1): continue
            tail=visit(left-1,j,after,extreme or d<k or d>23-k)
            if tail is not None: return (d,)+tail
        return None
    return visit(M,0,0,k<0)


def four_groups(n,arcs):
    """Try every labelled central path, including paths with a degree-one end."""
    adj=adjacent(n,arcs); aset=set(arcs)
    for w,v in arcs:
        for u in adj[v]:
            if u==w or (u,v) not in aset: continue
            for z in adj[w]:
                if z==v or (w,z) not in aset: continue
                core={u,v,w,z}
                if all(x in core or (len(adj[x])==1 and ((x,adj[x][0]) in aset and adj[x][0] in (u,v)
                      or (adj[x][0],x) in aset and adj[x][0] in (w,z))) for x in range(n)):
                    return True
    return False


def leaf_groups(n,arcs):
    adj=adjacent(n,arcs); aset=set(arcs)
    return {(x,s):tuple(v for v in adj[x] if len(adj[v])==1 and ((x,v) in aset)==s)
            for x in range(n) for s in (False,True)}


def csv_table(header,rows):
    out=StringIO(); writer=csv.writer(out,lineterminator='\n'); writer.writerow(header); writer.writerows(rows)
    return out.getvalue()


def audit_scanner(n,shapes,lines):
    reps=missed_by_shared(n,shapes,lines)
    if n==12:
        with (HERE.parent/'38'/'shallow_witnesses.csv').open() as f:
            assert set(reps)=={row['canonical'] for row in csv.DictReader(f) if int(row['n'])==n}
    for arcs in reps.values():
        roots=deep.root_choices(n,deep.base.adjacency(n,arcs)); assert deep.margins(roots)[1]<0
    return reps


def tree_data(key,arcs):
    n=13; adj=adjacent(n,arcs); t=pivot.graph(range(n),arcs)
    pairs=tuple(pivot.requirements(t,x) for x in range(n)); available=pivot.complement(24,pairs)
    witness=scores(available,-1)
    if witness is None: return 'pivot',None
    if four_groups(n,arcs): return 'spine',None
    groups=leaf_groups(n,arcs); r=max(map(len,groups.values())); k=n-r-1
    witness=scores(available,k)
    if witness is None: return 'deferred',None
    core=sum(len(l)>1 for l in adj); roots=deep.root_choices(n,deep.base.adjacency(n,arcs))
    margin=deep.margins(roots)[1]; deep.certificates(n,arcs,roots,margin)
    gap=tuple(min(max(0,need_in-23+d,need_out-d) for d in witness) for need_in,need_out in pairs)
    assert all(g>0 for g in gap)
    row=(core,key,deep.base.arc_text(arcs),margin,r,k,' '.join(f'{u}/{v}' for u,v in pairs),
         ' '.join(map(str,available)),' '.join(map(str,witness)),' '.join(map(str,gap)))
    return 'uncovered',row


def screen(shapes,lines):
    reps=audit_scanner(13,shapes,lines); counts=Counter(); rows=[]
    for j,(key,arcs) in enumerate(reps.items()):
        status,row=tree_data(key,arcs); counts[status]+=1
        if row: rows.append(row)
        if j%40==0:
            for f in (pivot.split_at,pivot.cost,pivot.forest): f.cache_clear()
    overall=sum(deep.oriented_count((g:=adjacent(13,t)),deep.centers(g)) for t in shapes)
    assert overall==2266502
    counts['shared']=overall-len(reps); assert sum(counts.values())==overall
    return counts,sorted(rows)


def scan(n,shapes,binary):
    inp=''.join(' '.join(map(str,[n,*itertools.chain.from_iterable(t)]))+'\n' for t in shapes)
    return subprocess.check_output([str(binary)],input=inp,text=True)


def run():
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'shared_scan'
        subprocess.run(['g++','-std=c++17','-O2',str(HERE/'shared_scan.cpp'),'-o',str(binary)],check=True)
        for n in (12,13):
            shapes=shapes_at(n); data=scan(n,shapes,binary)
            if n==12: audit_scanner(n,shapes,data)
            else: counts,rows=screen(shapes,data)
    print(dict(counts),flush=True)
    return {'screen_counts.csv':csv_table(('criterion','classes'),sorted(counts.items())),
            'score_gaps.csv':csv_table(('nonleaves','canonical','arcs','shared_margin','deferred_count','k',
              'in_out_by_pivot','scores_outside_intervals','witness_scores','missing_by_pivot'),rows)}

if __name__=='__main__':
    parser=argparse.ArgumentParser(); group=parser.add_mutually_exclusive_group(required=True)
    group.add_argument('--write',action='store_true'); group.add_argument('--check',action='store_true'); args=parser.parse_args()
    for name,content in run().items():
        path=HERE/name
        if args.write: path.write_text(content)
        else: assert path.read_text()==content,name
