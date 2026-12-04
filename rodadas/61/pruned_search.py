"""Fixed-order certificates for the pruned trees, using small branch budgets."""
from functools import cache
from leaf_catalog import graph, split_at, components
from port_emit import lean_list, rule_list, vector
from port_search import (groups, limits, ok, orders, req, residual_scores,
                         sh, single_schedule, window)


def rooted_paths(t):
    vs, arcs = t
    adj = {v:set() for v in vs}
    for u,v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    for reverse in (False,True):
        edges = {(v,u) for u,v in arcs} if reverse else set(arcs)
        for root in vs:
            if any(v==root for _,v in edges):
                continue
            parent, depth, queue = {root:root}, {root:0}, [root]
            for x in queue:
                for y in sorted(adj[x]):
                    if y not in parent:
                        parent[y]=x
                        depth[y]=depth[x]+1
                        queue.append(y)
            if all(sum(y!=v and parent[y]==v and (y,v) in edges for y in vs)<=1 for v in vs):
                return root,parent,depth,reverse
    return None


def path_proof(w,t,M,name):
    result=rooted_paths(t)
    if not result or M<2*len(t[0])-2:
        return False
    root,parent,depth,reverse=result
    T=w.declare(t)
    H='(rev (edge '+T+'))' if reverse else '(edge '+T+')'
    witness='root'+name
    w.put(f'def {witness} : Rooting {H} :=',
          f'  ⟨{root},{vector(parent[v] for v in t[0])},{vector(depth[v] for v in t[0])},rfl,by decide,by decide,by decide⟩')
    lines=[f'theorem {name} : Universal (edge {T}) {M} := by','  intro V _ R ht size']
    if reverse:
        lines+=['  apply Rooting.by_reversal (D:=edge '+T+') '+str(M)+' _ R ht size','  intro U _ R ht size']
    lines += [f'  exact {witness}.paths_on (by decide) (by decide) (by decide) R ht (by rw [Fintype.card_fin]; omega)']
    w.put(*lines)
    return True


@cache
def local_data(t):
    """Restrict expensive recursive bounds to components of at most twelve vertices."""
    def fits(parts):
        return all(len(c[0])<=12 for side in parts for c in side)
    roots=[p for p in t[0] if fits(split_at(t,p))]
    needs=[req(t,p) for p in roots]
    plans=[]
    for x,y in t[1]:
        pieces=groups(t,x,y)
        if all(all(len(c[0])<=12 for c in components(piece)) for piece in pieces):
            plans.extend((x,y,o,amount) for o,amount in orders(sh(t,x,y)))
    return roots,needs,plans


def local_proof(w,t,M,name):
    g=w.declare(t)
    roots, needs, plans=local_data(t)
    interval=window(M,needs)
    def single(indices):
        return rule_list([w.pivot(t,roots[j]) for j in indices],'Rule',g)
    if interval:
        _,a,b,which=interval
        w.put(f'theorem {name} : Universal (edge {g}) {M} :=',
              f'  by_window {single(which)} {M} {a} {b} (by decide) (by decide)')
        return True
    uncovered=residual_scores(M,needs)
    remaining={(high,low):limits(M,high,low) for high in uncovered for low in uncovered
               if high>=M//2 and low+M//2<M}
    chosen=[]
    while remaining and plans:
        pick=max(plans,key=lambda item:sum(ok(item[3],cap) for cap in remaining.values()))
        rest={pair:cap for pair,cap in remaining.items() if not ok(pick[3],cap)}
        if len(rest)==len(remaining):
            break
        chosen.append(pick)
        remaining=rest
    if not remaining:
        pairs=rule_list([w.pair(t,*item) for item in chosen],'PortOrder.Rule',g)
        w.put(f'theorem {name} : Universal (edge {g}) {M} :=',
              f'  PortOrder.by_crossing {single(range(len(roots)))} {pairs} {M} {M//2}'
              ' (by decide) (by decide) (by decide)')
        return True
    if not uncovered or uncovered[-1]-uncovered[0]>5:
        return False
    for reverse in (False,True):
        H=graph(t[0],[(v,u) for u,v in t[1]]) if reverse else t
        lo,hi=(M-1-uncovered[-1],M-1-uncovered[0]) if reverse else (uncovered[0],uncovered[-1])
        schedule=single_schedule(H,M,lo,hi)
        if schedule is None:
            continue
        root,steps=schedule
        G=w.declare(H)
        tag='grow'+name
        grade=tag+'grade'
        w.put(f'def {grade} : Fin {len(t[0])} → ℕ := {vector(M//2 if v==root else 0 for v in t[0])}')
        singleton=graph(range(1),[])
        S=w.declare(singleton); cert=w.prove(singleton)
        w.put(f'theorem {tag} : PortOrder.Middle (edge {G}) {M} {lo} {hi} := by',
              '  intro R ht deg',
              f'  apply ScoreSeed.run (edge {G}) {grade} {M} {lo} {hi} '+finite_root(root),
              '    '+lean_list([f'({v},{u},{str(b).lower()},0)' for v,u,b,_ in steps])+' (by decide) R ht deg',
              f'  exact ScoreSeed.start (edge {G}) (edge {S}) {grade} '+finite_root(root)+' '+vector([0]*len(t[0])),
              f'    1 {M//2} {hi} (by exact @{cert}) (by decide) (by decide) (by decide)',
              '    R ht (fun v => (deg v).2) (by decide) (by decide)')
        mid=f'(PortOrder.turn_middle (D:=edge {g}) (E:=edge {G}) (by decide) {tag} (by decide))' if reverse else tag
        w.put(f'theorem {name} : Universal (edge {g}) {M} :=',
              f'  ScoreSeed.by_scores {single(range(len(roots)))} {M} {uncovered[0]} {uncovered[-1]} (by decide) {mid}')
        return True
    return False


def finite_root(root):
    return '{'+str(root)+'}'
