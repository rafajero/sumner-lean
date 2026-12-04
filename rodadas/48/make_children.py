"""Reconstruct all labelled single-leaf extensions of two explicit seeds."""
import argparse
import csv
import io
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '41'))
from make_proofs import Certificates, graph, requirements
from make_certificates import lean_list


def rooting(t, root):
    nodes, edges = t
    adj = {v: set() for v in nodes}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    parents, depths = {root:root}, {root:0}
    todo = [root]
    for u in todo:
        for v in sorted(adj[u]):
            if v not in parents:
                todo.append(v)
                parents[v], depths[v] = u, depths[u]+1
    assert len(todo) == len(nodes) and len(edges)+1 == len(nodes)
    return parents, depths


def permutation(n, parent):
    """Carry the chosen parent to one representative using automorphisms."""
    images = list(range(n))
    if 7 <= parent <= 12:
        for i in range(1, 7):
            images[i],images[i+6] = images[i+6],images[i]
    value = images[parent]
    representative = 2 if 2 <= value <= 6 else 13 if value >= 13 else value
    for i,v in enumerate(images):
        if v == representative:
            images[i] = value
        elif v == value:
            images[i] = representative
    assert images[parent]==representative and sorted(images)==list(range(n))
    return representative, images


def protect(writer, t, title):
    n, root = len(t[0]), 7
    g = writer.declare(t)
    req = [requirements(t,x) for x in t[0]]
    sinks = [i for i,(a,b) in enumerate(req) if b==0]
    sources = [i for i,(a,b) in enumerate(req) if a==0]
    sink = min(sinks,key=lambda x:req[x][0])
    source = min(sources,key=lambda x:req[x][1])
    # 8,...,12 are the five outward leaves of the intact second star.
    leaves = list(range(8,13))
    if max(req[sink][0],req[source][1]) <= n+len(leaves)-1:
        parents,depths = rooting(t,root)
        L=lean_list(list(map(str,leaves))).replace('[','{').replace(']','}')
        low,high = writer.rule(t,sink),writer.rule(t,source)
        def array(values): return '('+lean_list([str(values[x]) for x in t[0]])+').get'
        writer.lines.extend([f'private noncomputable def root{title} : Rooting (edge {g}) :=',
            f'  ⟨{root},{array(parents)},{array(depths)},rfl,by decide,by decide,by decide⟩',
            f'theorem {title} : Universal (edge {g}) {2*n-2} :=',
            f'  LeafStep.with_reserve (by decide) root{title} {L} true (by decide) (by decide)',
            f'    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)',
            f'    {low} {high} (by decide) (by decide) (by decide) (by decide)',''])
        return g, 'five deferred leaves', f'{sink}:{req[sink][0]}, {source}:{req[source][1]}'
    # A vertex has at least n-1 predecessors. Cover every resulting outdegree.
    M=2*n-2
    window=set(range(n-1))
    def covers(x):
        a,b=req[x]
        return {d for d in window if b<=d and d+a<M}
    pivots=[]
    while window:
        x=max(t[0],key=lambda v:len(covers(v)))
        covered=covers(x)
        assert covered,(title,window)
        pivots.append(x)
        window-=covered
    rules=[writer.rule(t,x) for x in pivots]
    collection='('+lean_list(rules)+f' : List (Rule (edge {g}))).get'
    writer.lines += [f'theorem {title} : Universal (edge {g}) {M} :=',
                     f'  by_window {collection} {M} {n-1} 0 (by decide) (by decide)','']
    return g,'degree window',', '.join(f'{x}:{req[x]}' for x in pivots)


def batch(writer, base, stage):
    n=len(base[0]); M=2*n
    g=writer.declare(base)
    reps=(0,1,2,13)
    classes={}
    for i,p in enumerate(reps):
        for b in (False,True):
            arc=(p,n) if b else (n,p)
            child=graph(range(n+1),[*base[1],arc])
            title=f'stage{stage}rep{i}'+('Out' if b else 'In')
            name,method,detail=protect(writer,child,title)
            classes[p,b]=(name,method,detail,title,child)
    # Keep the graph definitions and local proofs shared. Prove every label
    # transfer using finite lists in the kernel.
    name=f'gen{stage}'; seq=[]
    for p in reps:
        seq.append('('+classes[p,False][0]+', '+classes[p,True][0]+')')
    writer.lines.extend([f'noncomputable def {name} (i : Fin 4) (b : Bool) : Edges {n+1} :=',
      f'  let g := ({lean_list(seq)} : List (Edges {n+1} × Edges {n+1})).get i',
      '  if b then g.2 else g.1',
      f'private theorem cert{stage} (i : Fin 4) (b : Bool) : Universal (edge ({name} i b)) {M} := by',
      '  intro V _ R ht room',
      '  have cases4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega',
      '  rcases cases4 with rfl|rfl|rfl|rfl <;> cases b'])
    for p in reps:
        for b in (False,True): writer.lines.append(f'  · exact {classes[p,b][3]} R ht room')
    perms=[]; roles=[]; rows=[]
    for p in range(n):
        rep,perm=permutation(n,p)
        assert set((perm[x],perm[y]) for x,y in base[1])==set(base[1])
        perms.append(lean_list(list(map(str,perm))))
        roles.append(str(reps.index(rep)))
        for b in (False,True):
            child=classes[rep,b][4]
            new=(perm[p],n) if b else (n,perm[p])
            assert set(child[1]) == set(base[1])|{new}
            rows.append([n,p,'parent to leaf' if b else 'leaf to parent',rep,classes[rep,b][1],classes[rep,b][2],M])
    writer.lines.extend(['', f'private noncomputable def orbit{stage} : Fin {n} → Fin 4 := ({lean_list(roles)} : List (Fin 4)).get',
      f'private noncomputable def permutation{stage} (p : Fin {n}) : Fin {n} → Fin {n+1} :=',
      f'  let rows : List (Fin {n} → Fin {n+1}) := ['])
    for i,row in enumerate(perms):writer.lines.append(f'    ({row} : List (Fin {n+1})).get'+(',' if i+1<n else ']'))
    writer.lines.extend(['  rows.get p',
      f'private noncomputable def map{stage} (p : Fin {n}) : Option (Fin {n}) → Fin {n+1} :=',
      f'  fun v => v.elim (Fin.last {n}) (permutation{stage} p)',
      f'private theorem inject{stage} : ∀ p u v, map{stage} p u=map{stage} p v → u=v := by decide',
      f'private theorem checkOld{stage} : ∀ p b, {g}.all (fun a => decide (edge ({name} (orbit{stage} p) b)',
      f'    (map{stage} p (some a.1)) (map{stage} p (some a.2)))) = true := by decide',
      f'private theorem old{stage} (p b) (a) (ha : a ∈ {g}) : edge ({name} (orbit{stage} p) b)',
      f'    (map{stage} p (some a.1)) (map{stage} p (some a.2)) :=',
      f'  of_decide_eq_true (List.all_eq_true.mp (checkOld{stage} p b) a ha)',
      f'private theorem leaf{stage} : ∀ p b, MixedBrooms.Attachment.Graft.orient (edge ({name} (orbit{stage} p) b)) b',
      f'    (map{stage} p (some p)) (map{stage} p none) := by unfold MixedBrooms.Attachment.Graft.orient; decide',
      f'abbrev seed{n} := {g}',
      f'theorem extensions{n} (p : Fin {n}) (b : Bool) :',
      f'    Universal (LeafStep.Child (edge seed{n}) p b) {M} := by',
      f'  exact @LeafStep.labelled {n} {M} {g} p b ({name} (orbit{stage} p) b) (map{stage} p)',
      f'    (inject{stage} p) (old{stage} p b) (leaf{stage} p b) (by exact @cert{stage} (orbit{stage} p) b)',''])
    return rows


def generate():
    source=json.loads((HERE/'seed.json').read_text())
    assert source['id']=='c16-329271849' and source['method']=='star-family'
    base=graph(range(16),[tuple(map(int,a.split('>'))) for a in source['arcs'].split(',')])
    seed17=graph(range(17),[*base[1],(16,0)])
    w=Certificates()
    w.lines=['import Sumner_RepeatLeaf','','namespace SumnerLocal.ThreeArmBounds.Pivot.LeafTrials',
             'open SinkExtension','','set_option maxHeartbeats 1200000','set_option maxRecDepth 12000','']
    protect(w,base,'original_in_30')
    rows=batch(w,base,1)+batch(w,seed17,2)
    w.lines.append('end SumnerLocal.ThreeArmBounds.Pivot.LeafTrials')
    out=io.StringIO();wr=csv.writer(out,lineterminator='\n')
    wr.writerow(['seed_order','parent','direction','orbit_representative','certificate','pivots_and_costs','host_order']);wr.writerows(rows)
    print('Labelled extensions',Counter(r[0] for r in rows),'certificates',Counter((r[0],r[4]) for r in rows),flush=True)
    return {'Sumner_LeafTrials.lean':'\n'.join(w.lines)+'\n','extensions.csv':out.getvalue()}


if __name__=='__main__':
    ap=argparse.ArgumentParser();mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',action='store_true');mode.add_argument('--check',action='store_true')
    args=ap.parse_args()
    for name,content in generate().items():
        target=HERE/name
        if args.write:target.write_text(content)
        else:assert target.read_text()==content,name
