"""Evaluate the published root cost from the components themselves, independent of Lean's score."""
from collections import defaultdict, deque
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '82'))
from verify_moves import new_host, prev

BASE = list(prev.ARCS)

def tree(t):
    return BASE + [(17 + 2*i,0) for i in range(t)] + [(8,18 + 2*i) for i in range(t)]

def rooted(t, root, reverse):
    arcs = tree(t)
    size = 17 + 2*t
    adj = [set() for _ in range(size)]
    for x,y in arcs:
        adj[x].add(y)
        adj[y].add(x)
    distance = {root:0}
    queue = deque([root])
    while queue:
        x = queue.popleft()
        for y in adj[x] - distance.keys():
            distance[y] = 1 + distance[x]
            queue.append(y)
    assert len(distance)==size and len(arcs)==size-1 and sum(len(c)==1 for c in adj)==8+2*t
    pairs = [(y,x) for x,y in arcs] if reverse else arcs
    up = {x:y for x,y in pairs if distance[y] < distance[x]}
    heads = set(up.values())
    components = defaultdict(set)
    for x in set(up) | heads:
        y = x
        while y in up:
            y=up[y]
        components[y].add(x)
    cost = sum(len(C) + len(C-heads) - 2 for C in components.values())
    assert cost == len(up) + sum(max(0, list(up.values()).count(v)-1) for v in heads)
    return cost, components, up

def run():
    for f, token in [('Root29.lean','def arcs :'),('Sumner_Family83.lean', 'def base :')]:
        line = (HERE/f).read_text().split(token,1)[1].split(':=',1)[1].split(']',1)[0]
        assert set((int(i),int(j)) for i,j in re.findall(r'\((\d+),(\d+)\)',line)) == set(BASE)
    base = [[rooted(0,r,b)[0] for r in range(17)] for b in (False,True)]
    for t in range(7):
        census=[]
        for b in (False,True):
            scores = [rooted(t,r,b)[0] for r in range(17+2*t)]
            representatives = list(range(17)) + [v for _ in range(t) for v in (11,14)]
            assert scores == [base[b][r]+2*t for r in representatives]
            census.append((min(scores),[r for r,v in enumerate(scores) if v==min(scores)]))
        if t<3: print('Added pairs:',t,'root minima and witnesses (forward/reverse):',census)
    score,C,up=rooted(0,12,False)
    assert score==5 and C=={0:{11,0},4:{13,6,5,4},8:{16,8}}
    print('Root 12: directed paths 11-0, 13-6-5-4, 16-8. Cost 5.')
    host=new_host()
    f=(0,1,12,13,2,5,6,7,8)
    table=prev.rows(host,f)
    residual=[s if i!=3 else set() for i,s in enumerate(table)]
    rank,_,critical=prev.max_def(residual)
    assert rank==7 and critical=={3,9,10,11} and table[3]=={3,4,29,30,31}
    assert prev.matching(table)==8
    print('R82: residual rank 7; forced 3,9,10,11; exceptional choices 3,4,29,30,31; final rank 8.')

if __name__=='__main__':
    run()
