"""Certify every single-leaf extension of Mat's near-regular seed."""
import argparse
import csv
from functools import cache
from io import StringIO
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent/'41'))
from make_proofs import Certificates, graph, normalized, cost, requirements
from make_certificates import lean_list

def seq(items):
    return lean_list([str(x) for x in items])

def vec(items):
    return '('+seq(items)+').get'

def fs(items):
    return '{'+', '.join(str(x) for x in items)+'}'

def adjacency(t):
    adj=[[] for _ in t[0]]
    for x,y in t[1]:
        adj[x].append((y,True))
        adj[y].append((x,False))
    return adj

def rooted(adj,root):
    def walk(u,parent):
        children=sorted((b,walk(v,u)) for v,b in adj[u] if v!=parent)
        key=tuple((b,info[0]) for b,info in children)
        order=(u,)+sum((info[1] for _,info in children),())
        return key,order
    return walk(root,None)

def low_bound(M,hi,t):
    if t==0:return 0
    return max(c for c in range(M+1) if M*(M-1)<=2*(c*(t-1)+(M-c)*hi))

def schedule(t,M,lo,hi,extra=None):
    adj=adjacency(t)
    n=len(adj)
    high=M//2
    seed_room=M-low_bound(M,hi,high)
    internal=[i for i in t[0] if len(adj[i])>1]
    for k in range(1,min(seed_room,8,len(internal))+1):
        for core in combinations(internal,k):
            if extra and extra[0] in core:continue
            sub=normalized(graph(core,[(i,j) for i,j in t[1] if i in core and j in core]))
            if len(sub[1])!=k-1 or cost(sub)>seed_room:continue
            order=list(core)
            seen=set(core)
            parent={}
            for u in order:
                for v,b in adj[u]:
                    if v not in seen:
                        seen.add(v)
                        order.append(v)
                        parent[v]=(u,b)
            grade=[high if i in core else 0 for i in t[0]]
            if extra:grade[extra[0]]=extra[1]
            @cache
            def extend(used):
                count=used.bit_count()
                if count==n:return ()
                for v in order[k:]:
                    u,b=parent[v]
                    if used>>v&1 or not used>>u&1:continue
                    forbidden=low_bound(M,hi,grade[v])
                    opposite=sum(bool(used>>w&1) and direction!=b for w,direction in adj[u])
                    available=max(lo,grade[u]) if b else M-1-hi
                    if count-opposite+forbidden>available:continue
                    after=extend(used|1<<v)
                    if after is not None:return ((v,u,b,forbidden),)+after
                return None
            steps=extend(sum(1<<v for v in core))
            if steps is not None:return core,sub,grade,steps
    return None

def pick_rules(t,M):
    req=[requirements(t,x) for x in t[0]]
    gaps=[d for d in range(M) if not any(b<=d<M-a for a,b in req)]
    lo,hi=min(gaps),max(gaps)
    missing={d for d in range(M) if d<lo or d>hi}
    selected=[]
    while missing:
        def hits(x):
            a,b=req[x]
            return {d for d in missing if b<=d<M-a}
        x=max(t[0],key=lambda x:len(hits(x)))
        assert hits(x)
        selected.append(x)
        missing-=hits(x)
    return lo,hi,selected

def emit_bounded(w,out,t,title,M):
    n=len(t[0]);g=w.declare(t)
    lo,hi,selected=pick_rules(t,M)
    result=schedule(t,M,lo,hi)
    if result is None:
        for extra in ((x,k) for k in range(lo+1,M//2+1) for x in t[0]):
            result=schedule(t,M,lo,hi,extra)
            if result is not None:break
    assert result is not None,(title,lo,hi)
    core,sub,grade,steps=result
    sg=w.declare(sub);cert=w.prove(sub)
    to_core=[core.index(x) if x in core else 0 for x in t[0]]
    checks=[w.rule(t,x) for x in selected]
    data=seq([f'({x},{p},{str(b).lower()},{B})' for x,p,b,B in steps])
    out.extend([f'private noncomputable def grade{title} : Fin {n} → ℕ := {vec(grade)}',
        f'theorem {title} : Universal (edge {g}) {M} := by',
        f'  apply ScoreSeed.by_scores ({seq(checks)} : List (Rule (edge {g}))).get {M} {lo} {hi} (by decide)',
        '  intro R ht scores',
        f'  apply ScoreSeed.run (edge {g}) grade{title} {M} {lo} {hi} {fs(core)}',
        f'    {data} (by decide) R ht scores',
        f'  exact ScoreSeed.start (edge {g}) (edge {sg}) grade{title} {fs(core)} {vec(to_core)}',
        f'    {cost(sub)} {M//2} {hi} (by exact @{cert}) (by decide) (by decide) (by decide)',
        '    R ht (fun v => (scores v).2) (by decide) (by decide)',''])
    return g,(lo,hi,' '.join(map(str,selected)),' '.join(map(str,core)),
        ' '.join(f'{i}:{d}' for i,d in enumerate(grade) if d and i not in core),
        ' '.join(str(x) for x,*_ in steps))

def header(imports,ns):
    return ['import '+x for x in imports]+['','namespace SumnerLocal.ThreeArmBounds.Pivot.'+ns,
            'open SinkExtension','','set_option maxHeartbeats 1400000','set_option maxRecDepth 12000','']

def generate():
    s=json.loads((HERE/'seed.json').read_text())
    assert s['id']=='c16-017050511' and s['proof']['remaining_scores']==[14,15]
    base=graph(range(16),[tuple(map(int,e.split('>'))) for e in s['arcs'].split(',')])
    roots=[rooted(adjacency(base),x) for x in base[0]]
    w=Certificates()
    name='NearLeaf'
    closing='end SumnerLocal.ThreeArmBounds.Pivot.'+name
    w.lines=header(['Sumner_ScoreSeed'],name)
    gg=w.declare(base)
    middle=header(['Sumner_NearPieces'],name)
    final=header(['Sumner_NearChildren'],name)
    rows=[]; group={}; results={}; dispatch=[]
    for p,(key,ordered) in enumerate(roots):
        rep=group.setdefault(key,p)
        mapping=dict(zip(ordered,roots[rep][1]))
        mapped=[mapping[v] for v in base[0]]
        assert sorted(mapped)==list(base[0]) and mapping[p]==rep
        assert {(mapping[u],mapping[v]) for u,v in base[1]}==set(base[1])
        final.extend([f'private noncomputable def m{p} : Option (Fin 16) → Fin 17 :=',
            f'  fun i => i.elim 16 ({seq(mapped)} : List (Fin 17)).get'])
        for b in (False,True):
            tag=str(rep)+('Out' if b else 'In')
            title='case'+tag
            if p==rep:
                t=graph(range(17),base[1]+(((p,16) if b else (16,p)),))
                results[rep,b]=emit_bounded(w,middle,t,title,32)
            child,details=results[rep,b]
            truth=str(b).lower()
            local='at'+str(p)+('Out' if b else 'In')
            rows.append([p,truth,rep,*details])
            final.extend([f'private theorem {local} : Universal (LeafStep.Child (edge {gg}) {p} {truth}) 32 :=',
              f'  @LeafStep.labelled 16 32 {gg} {p} {truth} {child} m{p} (by decide)',
              '    (fun a ha => of_decide_eq_true (List.all_eq_true.mp',
              f'      (show {gg}.all (fun a => decide (edge {child} (m{p} (some a.1)) (m{p} (some a.2))))=true by decide) a ha))',
              f'    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by exact @{title})',''])
            dispatch.append(local)
    final.extend([f'abbrev seed := {gg}','theorem all_children (p : Fin 16) (b : Bool) :',
        '    Universal (LeafStep.Child (edge seed) p b) 32 := by',
        '  intro V _ R ht N','  have h : '+' ∨ '.join('p='+str(i) for i in range(16))+' := by omega',
        '  rcases h with '+'|'.join(['rfl']*16)+' <;> cases b',*['  · exact '+x+' R ht N' for x in dispatch]])
    buf=StringIO();cw=csv.writer(buf,lineterminator='\n');cw.writerow(['parent','parent_to_leaf','representative','min_score','max_score','pivots','high_seed','additional_score','growth_order']);cw.writerows(rows)
    print(f'{len(rows)} labelled placements, {len(results)} rooted representatives; all certified at order 32.',flush=True)
    return {f'Sumner_Near{k}.lean':'\n'.join(lines+['',closing,'']) for k,lines in [('Pieces',w.lines),('Children',middle),('All',final)]}|{'extensions.csv':buf.getvalue()}

if __name__=='__main__':
    parser=argparse.ArgumentParser(); m=parser.add_mutually_exclusive_group(required=True)
    m.add_argument('--write',action='store_true');m.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for f,s in generate().items():
        if args.write:(HERE/f).write_text(s)
        else:assert (HERE/f).read_text()==s,f
