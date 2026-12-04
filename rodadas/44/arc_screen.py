"""Exhaustive score and host-arc test with the static Hall budgets from round 39."""
from collections import deque
from functools import cache
from itertools import combinations

N=24

def budgets(graph):
    import classify_pivots as pivot
    nodes,edges=graph
    choices=[]
    for x,y in edges:
        parts=[[],[],[],[]]
        for at,other,offset in ((x,y,0),(y,x,2)):
            for sign,trees in enumerate(pivot.split_at(graph,at)):
                parts[offset+sign].extend(t for t in trees if other not in t[0])
        assert sum(len(t[0]) for group in parts for t in group)==len(nodes)-2
        choices.append((x,y,tuple(pivot.forest(tuple(t)) for t in parts)))
    return choices

@cache
def fits(deg_x,deg_y,costs):
    # x→y: remove both pivots before computing sizes. At each pivot the two
    # external pools partition all N-2 remaining vertices.
    caps=(23-deg_x,deg_x-1,22-deg_y,deg_y)
    if min(caps)<0: return False
    active=[i for i,v in enumerate(costs) if v]
    for k in range(1,len(active)+1):
        for subset in combinations(active,k):
            both=({0,1}.issubset(subset) or {2,3}.issubset(subset))
            limit=N-2 if both else max(caps[i] for i in subset)
            if sum(costs[i] for i in subset)>limit: return False
    return True


def realize(seq,good):
    """Orient forced arcs, then assign every free pair's win by integral max flow."""
    wins=[0]*N; remaining=list(seq); games=[]
    for u,v in combinations(range(N),2):
        uv=(seq[u],seq[v]) not in good; vu=(seq[v],seq[u]) not in good
        if not uv and not vu: return None
        if uv and vu: games.append((u,v)); continue
        a,b=(u,v) if uv else (v,u); wins[a]|=1<<b;remaining[a]-=1
    if min(remaining)<0 or sum(remaining)!=len(games): return None
    if any(sum(u==i or v==i for u,v in games)<remaining[i] for i in range(N)): return None
    # Orient the free games arbitrarily, then transfer excess along directed
    # paths of reversible wins. This is the integral augmenting-path test.
    free=[set() for _ in range(N)]; excess=[-d for d in remaining]
    for u,v in games: free[u].add(v); excess[u]+=1
    while max(excess)>0:
        source=next(i for i in range(N) if excess[i]>0)
        pred={source:None}; todo=deque([source]); sink=None
        while todo and sink is None:
            u=todo.popleft()
            for v in sorted(free[u]):
                if v in pred: continue
                pred[v]=u;todo.append(v)
                if excess[v]<0: sink=v;break
        if sink is None: return None
        excess[source]-=1;excess[sink]+=1
        v=sink
        while v!=source:
            u=pred[v];free[u].remove(v);free[v].add(u);v=u
    for u in range(N):
        for v in free[u]: wins[u]|=1<<v
    assert tuple(mask.bit_count() for mask in wins)==seq
    assert all(((wins[u]>>v)^(wins[v]>>u))&1 for u,v in combinations(range(N),2))
    assert all((seq[u],seq[v]) not in good for u in range(N) for v in range(N) if wins[u]>>v&1)
    return tuple(wins)


def avoiding(allowed,k,good):
    def visit(i,seq,total,extreme):
        if len(seq)==N:
            if total==276 and extreme:
                return realize(seq,good)
            return None
        if i==len(allowed): return None
        value=allowed[i]; left=N-len(seq); best=allowed[-1]
        if total+left*value>276 or total+left*best<276: return None
        maximum=min(left,1 if (value,value) in good else N)
        if any((s,value) in good and (value,s) in good for s in set(seq)): maximum=0
        # High multiplicity first so examples are reproducible.
        for c in range(maximum,-1,-1):
            m=len(seq)+c; after=total+c*value
            if 2*after<m*(m-1): continue
            # The prefix slack is concave inside a run of equal scores.
            out=visit(i+1,seq+(value,)*c,after,extreme or (c>0 and (value<k or value>23-k)))
            if out is not None: return out
        return None
    return visit(0,(),0,False)


def actual_ports(host,u,v):
    remaining=((1<<N)-1)^(1<<u)^(1<<v)
    return tuple(remaining & z for z in (~host[u],host[u],~host[v],host[v]))


def hall_shortage(ports,costs):
    largest=0
    for mask in range(1,16):
        demand=0; union=0
        for i in range(4):
            if mask>>i&1: demand+=costs[i];union|=ports[i]
        largest=max(largest,demand-union.bit_count())
    return largest


def classify(row):
    import classify_pivots as pivot
    arcs=tuple(tuple(map(int,z.split('>'))) for z in row[2].split())
    pairs=budgets(pivot.graph(range(13),arcs)); available=tuple(map(int,row[7].split())); k=row[5]
    costs={t for _,_,t in pairs}
    good={(d,e) for d in available for e in available if any(fits(d,e,c) for c in costs)}
    host=avoiding(available,k,good)
    if host is None: return 'adjacent',None
    ports=[actual_ports(host,u,v) for u in range(N) for v in range(N) if host[u]>>v&1]
    errors=[min(hall_shortage(P,c) for P in ports) for x,y,c in pairs]
    outputs=tuple(t.bit_count() for t in host); assert min(min(d,23-d) for d in outputs)<k
    short=tuple(min(max(0,a-23+d,b-d) for d in outputs) for a,b in (tuple(map(int,t.split('/'))) for t in row[6].split()))
    return 'outside',(*row[:8],' '.join(map(str,outputs)),' '.join(map(str,short)),
        ' '.join(f'{x}>{y}:'+ '/'.join(map(str,c)) for x,y,c in pairs),
        ' '.join(map(str,errors)),' '.join(f'{v:06x}' for v in host))
