"""Generate additional labelled applications of the two-parent window, including reversals."""
import argparse
import csv
import sys
from pathlib import Path
from make_pieces import Certificates, graph, requirements
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'44'))
import census13 as census
from make_certificates import components, normalized, lean_list


def iso(edges, target):
    A=census.deep.base.adjacency(13,edges);B=census.deep.base.adjacency(13,target);code=census.deep.base.code
    for s in range(13):
        for t in range(13):
            if code(A,s)!=code(B,t):continue
            mapping={}
            def pair(x,y,p,q):
                mapping[x]=y
                xs=sorted((sign,code(A,u,x),u) for u,sign in A[x] if u!=p)
                ys=sorted((sign,code(B,v,y),v) for v,sign in B[y] if v!=q)
                assert [t[:2] for t in xs]==[t[:2] for t in ys]
                for (_,_,u),(_,_,v) in zip(xs,ys):pair(u,v,x,y)
            pair(s,t,-1,-1)
            assert len(set(mapping.values()))==13 and {(mapping[u],mapping[v]) for u,v in edges}==target
            return [mapping[i] for i in range(13)]
    return None


def generate():
    with (HERE.parent/'44'/'arc_verdicts.csv').open() as f:
        pending={r['canonical'] for r in csv.DictReader(f) if r['arc_verdict']=='outside' and r['published_caterpillar']=='0'}
    with (HERE.parent/'44'/'arc_gaps.csv').open() as f:
        entries=[{tuple(map(int,e.split('>'))) for e in r['arcs'].split()} for r in csv.DictReader(f) if r['canonical'] in pending]
    w=Certificates();w.lines=['import Sumner_TwoParentBranch','','namespace SumnerLocal.ThreeArmBounds.Pivot.MoreThirteen','open SinkExtension','']
    reverse_of={i:next(j for j,B in enumerate(entries,1) if iso(B,{(v,u) for u,v in A}) is not None)
                for i,A in enumerate(entries,1)}
    assert [reverse_of[i] for i in range(1,9)]==[5,4,6,2,1,3,8,7]
    results=[]
    for idx,arcs in enumerate(entries,1):
        if idx==1:continue  # This application is written out separately.
        G=graph(range(13),arcs); adj=census.adjacent(13,arcs)
        for x,y in sorted(arcs):
            I=sorted(z for z in adj[x] if z!=y and (z,x) in arcs)
            J=sorted(z for z in adj[y] if z!=x)
            if not I or not J or any(len(adj[z])!=1 for z in I+J) or any((y,z) not in arcs for z in J):continue
            rest=sorted(set(range(13))-{x,y,*I,*J}); H=normalized(graph(rest,[(u,v) for u,v in arcs if u in rest and v in rest]))
            m=census.pivot.forest(components(H)); r,s=len(I),len(J);a,g= requirements(G,x);l=max(s+len(rest),m+1)
            if max(0,2*a-1)+max(0,2*l-1)+1>=24 or g+r+s>24:continue
            name=w.declare(G);gate=w.rule(G,x);part=w.declare(H);body=w.prove(H); size=len(rest)
            positions={x:'.inl (.inl false)',y:'.inl (.inl true)'}
            for block,tag in [(I,'.inr (.inl {})'),(J,'.inr (.inr {})'),(rest,'.inl (.inr {})')]:
                positions.update((v,tag.format(i)) for i,v in enumerate(block))
            lst=lean_list([positions[v] for v in range(13)]); theorem=f'case{idx:02}'
            w.lines += [f'private def labels{idx} : Fin 13 → TwoParents.Nodes (Bool ⊕ Fin {size}) {r} {s} :=',f'  ({lst}).get',
                f'theorem {theorem} : Universal (edge {name}) 24 :=',
                f'  TwoParents.by_degree_window (edge {part}) (edge {name}) {m} {r} {s} 24 {a} {l} (by exact @{body}) {gate}',
                f'    ⟨labels{idx},(by decide : ∀ i j,labels{idx} i=labels{idx} j → i=j)⟩ (by decide)',
                '    (by decide) (by decide) (by decide) (by decide) (by decide)','']
            links=[(k,mapping) for k,A in enumerate(entries,1) if (mapping:=iso(A,{(v,u) for u,v in arcs})) is not None]
            assert len(links)==1;other,mapping=links[0];rev=w.declare(graph(range(13),entries[other-1]));f=f'back{idx}'
            w.lines += [f'private def {f} : Fin 13 → Fin 13 := ({lean_list(list(map(str,mapping)))}).get',
                f'theorem case{other:02} : Universal (edge {rev}) 24 := by',
                '  intro V _ R ht room',f'  obtain ⟨g,h⟩ := {theorem} (fun u v => R v u) (tournament_reverse ht) room',
                f'  let e : Fin 13 ↪ Fin 13 := ⟨{f},(by decide : ∀ i j,{f} i={f} j → i=j)⟩',
                f'  have arc : ∀ i j,edge {rev} i j → edge {name} ({f} j) ({f} i) := by decide',
                '  exact ⟨e.trans g,fun i j ij => h _ _ (arc i j ij)⟩','']
            results.append((idx,other));break
    assert set(results)=={(2,4),(3,6)},results
    w.lines.append('end SumnerLocal.ThreeArmBounds.Pivot.MoreThirteen');return '\n'.join(w.lines)+'\n'

if __name__=='__main__':
    parser=argparse.ArgumentParser();g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument('--write',action='store_true');g.add_argument('--check',action='store_true');a=parser.parse_args()
    p=HERE/'Sumner_MoreOrderThirteen.lean';text=generate()
    if a.write:p.write_text(text)
    else:assert p.read_text()==text
    print('Four further labelled applications and arc-reversal maps reconstructed.')
