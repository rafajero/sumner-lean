"""Read the original arc lists independently of the proof generator and check the reported coverage."""
import ast
import csv
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def table(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def sides(arcs, p, out):
    adjacency = {i: set() for i in range(16)}
    for u,v in arcs:
        adjacency[u].add(v)
        adjacency[v].add(u)
    seen = {p}
    opposite, forest = [], []
    for q in sorted(adjacency[p]):
        if q in seen:
            raise ValueError('the input graph contains a cycle')
        seen.add(q)
        stack, count = [q], 0
        while stack:
            v = stack.pop()
            count += 1
            for u in adjacency[v] - seen:
                seen.add(u)
                stack.append(u)
        dest = forest if ((p,q) in arcs) == bool(out) else opposite
        dest.append(count)
    assert len(seen)==16 and len(arcs)==15
    return tuple(sorted(opposite)), tuple(sorted(forest))


def readback():
    original = {r['id']:r['arcs'] for r in map(json.loads,(HERE.parent/'53'/'records.jsonl').read_text().splitlines())}
    outside = {r['id']:r['arcs'] for r in table(HERE/'adaptive_outside.csv')}
    assert len(outside)==420 and not outside.keys() & original.keys()
    all_arcs = {key:{tuple(map(int,e.split('>'))) for e in value.split(',')}
                for key,value in (original|outside).items()}
    seeds = {(r['mat_id'],int(r['pivot']),int(r['outgoing'])) for r in table(HERE.parent/'60'/'one_site_per_seed.csv')
             if r['certificate']=='mixed'}
    signatures = {sides(all_arcs[k],p,b) for k,p,b in seeds}
    eligible = set()
    matched = set()
    for key in outside:
        for p in range(16):
            for b in (0,1):
                left,right = sides(all_arcs[key],p,b)
                if left and max(left)==1 and right and max(right)>1:
                    eligible.add((key,p,b))
                    if (left,right) in signatures:
                        matched.add((key,p,b))
    assert len(eligible)==529 and len({key for key,_,_ in eligible})==302
    assert len(seeds)==6 and len(matched)==57 and len({key for key,_,_ in matched})==38
    sources='\n'.join(p.read_text() for p in sorted(HERE.glob('Sumner_PendantPieces*.lean')))
    graphs = {name:set(ast.literal_eval(arcs)) for name,arcs in
              re.findall(r'^def (g\d+) : Edges \d+ := (\[[^\n]*\])$',sources,re.M)}
    stored = {name:(key,graph,int(p),b=='true',int(margin)) for name,key,graph,p,b,margin in re.findall(
        r'noncomputable def (site\w+) : PendantPivot.Record :=\n  ⟨"(c16-\d+)",(g\d+),(\d+),(true|false),(\d+),',sources)}
    report=table(HERE/'cases.csv')
    checked=set()
    full=set()
    ordinary_from_zero=set()
    ordinary_from_one=set()
    margins={}
    unresolved=[]
    for row in report:
        g,p,b=row['mat_id'],int(row['pivot']),int(row['outgoing'])
        assert (g,p,b) not in checked
        checked.add((g,p,b))
        left,right=sides(all_arcs[g],p,b)
        f,a,d,B,delta,gap=(int(row[n]) for n in ('forest_order','opposite_leaves','branch_roots','forest_bound','threshold','margin'))
        assert sum(right)==f and len(right)==d and left==(1,)*a and delta==B-f
        assert gap==max(0,B+1-f-a-d)
        cost=list(map(int,row['pruned_extras_from_zero'].split()))
        assert len(cost)==delta and all(k>=0 for k in cost)
        entry=row['lean_entry']
        key,which,pivot,sign,margin=stored[entry]
        assert (key,pivot,int(sign),margin)==(g,p,b,gap) and graphs[which]==all_arcs[g]
        if row['group']=='base':
            assert (g,p,b) in seeds and gap==0 and not any(cost)
        else:
            assert (g,p,b) in matched
            margins[gap]=margins.get(gap,0)+1
            assert not any(cost), (g,p,b,cost)
            if gap==0 and not any(cost):
                full.add((g,p,b))
            if gap<=1 and max(cost,default=0)<=1:
                ordinary_from_zero.add((g,p,b))
            if gap<=3 and max(cost[1:],default=0)<=1:
                ordinary_from_one.add((g,p,b))
            for t,extra in enumerate(cost):
                if t>0 and (gap>2*t+1 or extra>1):
                    unresolved.append((g,p,b,t))
    assert checked==seeds|matched and len(stored)==len(checked)
    print('6 original sites; 420 outside trees; 529 pendant-side sites on 302 outside trees')
    print('57 matching sites on 38 outside trees; all original arcs and labels agree')
    print('Outside margins:',sorted(margins.items()))
    print('Degree criterion alone with 2n-3 on the whole quadrant:',len(full),'sites on',len({g for g,_,_ in full}),'trees')
    print('Degree criterion alone with 2n-2 on the whole quadrant:',len(ordinary_from_zero),'sites on',len({g for g,_,_ in ordinary_from_zero}),'trees')
    print('Outside with 2n-2 for every r>=0 and t>=1:',len(ordinary_from_one),'sites on',len({g for g,_,_ in ordinary_from_one}),'trees')
    assert not unresolved
    check_corners(report, all_arcs)


def check_corners(report, all_arcs):
    def key(row):
        return row['mat_id'], int(row['pivot']), int(row['outgoing'])
    margins={key(row):int(row['margin']) for row in report}
    expected={(site,r,t) for site,g in margins.items() for t in range((g+1)//2) for r in range(g-2*t)}
    actual={}
    compiled={}
    for p in HERE.glob('Sumner_PendantCorners*.lean'):
        source=p.read_text()
        namespace=p.stem.removeprefix('Sumner_')
        graphs={name:set(ast.literal_eval(edges)) for name,edges in
                re.findall(r'^def (g\d+) : Edges \d+ := (\[[^\n]*\])$',source,re.M)}
        for witness, old, pivot, outgoing, r, t, M in re.findall(
                r'theorem (corner\w+) : Universal \(PendantPivot.Growth \(edge (g\d+)\) (\d+) (true|false) (\d+) (\d+)\) (\d+)',source):
            compiled[namespace+'.'+witness]=(graphs[old],int(pivot),int(outgoing=='true'),int(r),int(t),int(M))
    used=set()
    for row in table(HERE/'corner_bounds.csv'):
        site=key(row)
        r,t,direct,best=map(int,[row['r'],row['t'],row['degree_extra'],row['best_extra']])
        assert (site,r,t) not in actual and direct==margins[site]-r-2*t>0 and 0<=best<=direct
        witness=row['lean_certificate']
        if witness:
            used.add(witness)
            assert compiled[witness]==(all_arcs[site[0]],site[1],site[2],r,t,29+2*r+2*t+best)
        else:
            assert best==direct
        actual[site,r,t]=best
    assert actual.keys()==expected and compiled.keys()==used
    families=table(HERE/'family_bounds.csv')
    assert [key(row) for row in families]==[key(row) for row in report]
    outside=[]
    for row in families:
        site=key(row)
        cost=max((v for (s,_,_),v in actual.items() if s==site),default=0)
        assert int(row['extra_for_all_counts'])==cost and int(row['margin'])==margins[site]
        if row['group']=='outside':
            outside.append((site,cost))
        else:
            assert cost==0
    print('Finite pairs below the stronger degree margin:',len(expected),'labelled certificates:',len(used))
    for e in (0,1):
        sites=[s for s,cost in outside if cost<=e]
        print('Final 2n-'+str(3-e)+' for all r,t>=0:',len(sites),'outside sites on',len({s[0] for s in sites}),'outside trees')
    misses=sorted((s,r,t) for (s,r,t),best in actual.items() if best>0)
    print('Pairs still above 2n-3:',misses)


if __name__=='__main__':
    readback()
