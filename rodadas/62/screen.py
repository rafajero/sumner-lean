"""Select the three single-branch profiles. Preserve all Mat labels and directions."""
from pathlib import Path
import csv,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'61'))
from sites import sides_at, template, tree, pruned
from leaf_catalog import bound, canonical, components, graph, normalized, split_at, add
from make_pendant import Reuse, vector, file_text, lean_list
from pruned_search import local_data, rooted_paths
from port_search import window, residual_scores, limits, ok, single_schedule, degree_cut, req, groups, orders, sh
from port_emit import rule_list, choose_single
from functools import cache

def sites():
    with (HERE.parent/'61'/'adaptive_outside.csv').open() as s:
        for row in csv.DictReader(s):
            T=tree(row)
            for p in T[0]:
                for b in (0,1):
                    sig=sides_at(T,p,b)
                    if sig and sig[0] in (1,2,3) and sig[1]==(15-sig[0],):
                        yield sig[0],row,p,b

@cache
def requirements(T,cap=12):
    if cap==12:return local_data(T)
    def small(forest):
        return all(len(c[0])<=cap for c in components(forest))
    roots=[p for p in T[0] if all(len(c[0])<=cap for side in split_at(T,p) for c in side)]
    needs=[req(T,p) for p in roots]
    plans=[]
    for x,y in T[1]:
        if all(small(g) for g in groups(T,x,y)):
            plans.extend((x,y,order,amount) for order,amount in orders(sh(T,x,y)))
    return roots,needs,plans

@cache
def quick(T,M,cap=12):
    """Find a short proof without optimizing the budget of large connected subtrees."""
    if M >= 2*len(T[0])-2 and rooted_paths(T): return 'path',()
    roots,needs,plans=requirements(T,cap)
    for i,(a,b) in enumerate(needs):
        if degree_cut(a,b)<=M: return 'one',(roots[i],a,b)
    win=window(M,needs)
    if win:
        _,lo,hi,ix=win
        return 'window',(lo,hi,tuple(roots[i] for i in ix))
    scores=residual_scores(M,needs)
    leftover={(h,l):limits(M,h,l) for h in scores for l in scores if h>=M//2 and l+M//2<M}
    selected=[]
    while leftover and plans:
        item=max(plans,key=lambda it:sum(ok(it[3],cap) for cap in leftover.values()))
        rest={p:cap for p,cap in leftover.items() if not ok(item[3],cap)}
        if len(rest)==len(leftover):break
        selected.append(item);leftover=rest
    if not leftover:
        pairs={(h,l) for h in range(M//2,M) for l in range(M-M//2)
               if not any(ok(c[3],limits(M,h,l)) for c in selected)}
        from port_search import select
        hits=[{p for p in pairs if any(b<=s<M-a for s in p)} for a,b in needs]
        ix=select(hits)
        return 'cross',(tuple(roots[i] for i in ix),tuple(selected))
    if scores and scores[-1]-scores[0]<=5:
        for flip in (False,True):
            T1=graph(T[0],[(v,u) for u,v in T[1]]) if flip else T
            lo,hi=(M-1-scores[-1],M-1-scores[0]) if flip else (scores[0],scores[-1])
            s=single_schedule(T1,M,lo,hi)
            if s is not None:
                return 'growth',(flip,lo,hi,s)
    return '',()

def main():
    from collections import Counter
    for a,row,p,b in sites():
        if a!=3:continue
        _,F,roots,_=template(row,p,b)
        B=bound(F);gap=B-15
        short=[quick(pruned(F,roots,j),24+2*j)[0] or '.' for j in range(B-12)]
        corner=[]
        for t in range((gap+1)//2):
            for r in range(gap-2*t):
                T=add(add(tree(row),p,b,t),p,not b,r)
                for ext in (0,1):
                    meth=quick(T,29+2*r+2*t+ext)[0]
                    if meth:break
                corner.append(str(ext) if meth else '.')
        print(row['id'],p,b,B,'cores',' '.join(short),'corners',''.join(corner),flush=True)
if __name__=='__main__': main()
