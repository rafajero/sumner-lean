"""Independent readback of the labelled sites and source declarations in rounds 57–60."""
import ast
import csv
import json
import re
from pathlib import Path
ROOT=Path(__file__).resolve().parent.parent

def table(round_no,name):return list(csv.DictReader((ROOT/str(round_no)/name).open()))

def directions(arcs,v):
    return {a for a,b in arcs if b==v},{b for a,b in arcs if a==v}

def components_at(arcs,p):
    remaining=set(range(16))-{p};out=[]
    while remaining:
        group={min(remaining)};stack=list(group)
        while stack:
            x=stack.pop()
            for y in set.union(*directions(arcs,x)) & (remaining-group):
                group.add(y);stack.append(y)
        remaining-=group
        joins=[(a,b) for a,b in arcs if (a==p and b in group) or (b==p and a in group)]
        assert len(joins)==1
        out.append((joins[0][0]==p,len(group)))
    return out

def readback():
    seeds={x['id']:{tuple(map(int,e.split('>'))) for e in x['arcs'].split(',')} for x in
           map(json.loads,(ROOT/'53'/'records.jsonl').read_text().splitlines())}
    del seeds['c16-028385219'],seeds['c16-223998902']
    source='\n'.join(p.read_text() for p in sorted((ROOT/'53').glob('Sumner_PortCases*.lean')))
    encoded={n:set(ast.literal_eval(v)) for n,v in re.findall(r'^def (g\d+) : Edges 16 := (\[.*\])$',source,re.M)}
    originals=set()
    for name,g in re.findall(r'id := "(c16-\d+)"\s+tree := (g\d+)',source):
        if name in seeds:
            assert seeds[name]==encoded[g] and name not in originals
            originals.add(name)
    assert originals==seeds.keys()
    expected=set()
    for name,arcs in seeds.items():
        for p in range(16):
            l,r=directions(arcs,p)
            if not l or not r:expected.add((name,p,int(bool(l))))
    rows=table(57,'thresholds.csv');checked=set()
    src57='\n'.join(p.read_text() for p in (ROOT/'57').glob('Sumner_PureSites*.lean'))
    for row in rows:
        name=row['mat_id'];p,b,d,B,a=map(int,(row['pivot'],row['outgoing_new_leaves'],row['degree'],row['forest_bound'],row['threshold']))
        key=(name,p,b);assert key not in checked;checked.add(key)
        assert d==sum(len(s) for s in directions(seeds[name],p)) and a==max(0,B-15-d)
        assert f'noncomputable def {row["lean_entry"]} : LeafCertificates.Entry' in src57
    assert checked==expected and len(expected)==994
    needed={(r['mat_id'],int(r['pivot']),int(r['outgoing_new_leaves']),j) for r in rows
            if int(r['threshold']) in (2,3) for j in range(1,int(r['threshold']))}
    gaps=table(58,'small_counts.csv')
    actual={(r['mat_id'],int(r['pivot']),int(r['outgoing']),int(r['leaf_count'])) for r in gaps}
    assert actual==needed and len(gaps)==len(actual)==186
    closed={k for k in needed if all(r['status']=='proved' for r in gaps if k[:3]==(r['mat_id'],int(r['pivot']),int(r['outgoing'])))}
    pairs=table(59,'pairs.csv');src59=(ROOT/'59'/'Sumner_CatalogPairs.lean').read_text()
    for row in pairs:
        arcs=seeds[row['mat_id']];p=int(row['incoming_leaves_at']);q=int(row['outgoing_leaves_at'])
        li,lo=directions(arcs,p);ri,ro=directions(arcs,q)
        assert not li and not ro and p!=q
        assert max(int(row[x]) for x in ('A_after_p','C_after_p'))<=15+len(lo)
        assert max(int(row[x]) for x in ('A_after_q','C_after_q'))<=15+len(ri)
        assert f'theorem {row["theorem"]} (r s : ℕ)' in src59
    mixed=table(60,'mixed_sites.csv');src60=(ROOT/'60'/'Sumner_CatalogMixed.lean').read_text()
    for row in mixed:
        p=int(row['pivot']);b=bool(int(row['outgoing_leaves']));arcs=seeds[row['mat_id']]
        groups=components_at(arcs,p);side=sorted(z for flag,z in groups if flag==b)
        assert len(side)>0 and max(side)>1 and sorted(map(int,row['same_side_component_sizes'].split()))==side
        assert sum(side)==int(row['same_side_order']) and 0<int(row['opposite_order'])==15-sum(side)
        assert int(row['threshold'])==int(row['same_side_bound'])-sum(side)
        assert f'noncomputable def {row["lean_entry"]} : MixedBranch.Entry' in src60
    choices=table(60,'one_site_per_seed.csv')
    assert len(choices)==len(seeds) and {z['mat_id'] for z in choices}==seeds.keys()
    assert [int(z['catalog_index']) for z in choices]==[i for i in range(72) if i not in (8,42)]
    assert sum(len(z['small_counts'].split()) for z in choices)==3
    print('70 original labelled seeds; 994 pure sites; 186 small counts;',len({k[:3] for k in closed}),'fully closed sites in the small-count batch;')
    print(len(pairs),'two-pivot pairs;',len(mixed),'mixed sites preserving nontrivial branches.')
if __name__=='__main__':readback()
