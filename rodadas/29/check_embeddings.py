"""Cross-check literal named arcs, the forest calculation, and concrete greedy embeddings."""
from dataclasses import dataclass, field
from itertools import product
from random import Random


@dataclass
class Figure:
    root: tuple
    kids: dict = field(default_factory=dict)
    edges: set = field(default_factory=set)

    def __post_init__(self):
        self.kids.setdefault(self.root, [])


def attach(a, b, parent=True, previous=False):
    assert a.kids.keys().isdisjoint(b.kids)
    kids = {**a.kids, **b.kids}
    edges = a.edges | b.edges
    if previous:
        edges.add((a.kids[a.root][-1], b.root))
    if parent:
        edges.add((a.root, b.root))
    kids[a.root] = [*a.kids[a.root], b.root]
    return Figure(a.root, kids, edges)


def packet_arm(i, outward, s, r):
    def v(role):
        return Figure((i, role))

    side = attach(attach(v('c'), v('a')), v('b'))
    g = attach(v('g'), v('z'), False)
    g = attach(g, side, False, True)
    g = attach(attach(g, v('p'), True, True), v('y'))
    stem = attach(v('u1'), g)
    for j in range(s):
        stem = attach(v(('s', j)), stem)
    u2 = attach(v('u2'), stem)
    if outward:
        tip = attach(attach(v('t'), v('x'), False), u2, True, True)
    else:
        tip = attach(v('t'), attach(u2, v('x')))
    for j in range(r):
        tip = attach(v(('r', j)), tip)
    return tip


def literal_arm(i, outward, s, r):
    base = [('p', 'g'), ('y', 'g'), ('g', 'u1'), ('p', 'c'),
            ('a', 'c'), ('b', 'c'), ('c', 'z')]
    base.append(('u2', 'x') if outward else ('x', 'u2'))
    path = ['u1', *[('s', j) for j in range(s)], 'u2', 't', *[('r', j) for j in range(r)]]
    base.extend(zip(path, path[1:]))
    return {((i, u), (i, v)) for u, v in base}, (i, path[-1])


def create(flags, lengths):
    a, b, c, direction, right, outer = flags
    arms = [packet_arm(i, flag, *counts) for i, (flag, counts) in enumerate(zip((a,b,c), lengths))]
    direct = [literal_arm(i, flag, *counts) for i, (flag, counts) in enumerate(zip((a,b,c), lengths))]
    edges = set.union(*(es for es, _ in direct))
    tips = [t for _, t in direct]
    centre, other = (1, 0) if right else (0, 1)
    edges.add((tips[0], tips[1]) if direction else (tips[1], tips[0]))
    edges.add((tips[2], tips[centre]) if outer else (tips[centre], tips[2]))
    K, J, C = arms[centre], arms[other], arms[2]
    to_j = bool(direction) != bool(right)
    to_c = not outer
    if to_j and to_c:
        plan = attach(attach(J, C, False), K, True, True)
    elif to_j:
        plan = attach(J, attach(K, C))
    elif to_c:
        plan = attach(C, attach(K, J))
    else:
        plan = attach(attach(K, J), C)
    assert plan.edges == {(v,u) for u,v in edges}
    assert len(plan.kids) == 33+sum(s+r for s,r in lengths)
    assert sum(not xs for xs in plan.kids.values()) == 18
    neighbors = {v: set() for v in plan.kids}
    for u,v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    assert sum(len(adj)==1 for adj in neighbors.values()) == 15
    assert not any(u==plan.root for u,_ in edges)
    assert len(edges)==len(neighbors)-1
    # Recover downward components from the literal adjacency list, independently of the packet layout.
    down = set()
    stack = [(plan.root, None)]
    visited = set()
    while stack:
        v, parent = stack.pop()
        assert v not in visited
        visited.add(v)
        for w in neighbors[v]-{parent}:
            stack.append((w, v))
            if (v,w) in edges:
                down.add((w,v))
    assert visited==set(neighbors)
    assert len(down) == 6 + a+b+c + int(to_j and to_c)
    assert len({w for w,v in down}) == len(down) == len({v for w,v in down})
    return plan, edges


def host(n, mode, seed):
    rng = Random(seed)
    rows = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            if mode==0:
                forward = True
            elif mode==1:
                forward = j-i<=n//2
            elif mode==2:
                a,b = 3*i//n,3*j//n
                forward = a==b or (a+1)%3==b
            else:
                forward = rng.getrandbits(1)
            x,y=(i,j) if forward else (j,i)
            rows[x].add(y)
    return rows


def local_order(rows):
    # Move a left endpoint after an interval if the move strictly reduces backward arcs.
    order = list(range(len(rows)))
    while True:
        moved = False
        for i,x in enumerate(order):
            surplus = 0
            for j in range(i+1, len(order)):
                surplus += 1 if order[j] in rows[x] else -1
                if surplus < 0:
                    order.insert(j, order.pop(i))
                    moved = True
                    break
            if moved:
                break
        if not moved:
            return order


def check_copy(plan, edges, rows, order):
    placed = {plan.root: order[0]}
    occupied = {order[0]: plan.root}
    for i,x in enumerate(order):
        if x not in occupied:
            continue
        sons = plan.kids[occupied[x]]
        available = [v for v in order[i+1:] if v not in occupied and v in rows[x]][:len(sons)]
        assert len(available)==len(sons)
        path = []
        for y in available:
            j = next((j for j,v in enumerate(path) if v in rows[y]),len(path))
            path.insert(j,y)
        for son,v in zip(sons, path):
            placed[son], occupied[v] = v,son
    assert set(placed)==set(plan.kids) and len(set(placed.values()))==len(placed)
    # rows represent the reversed host. Test every independent original named edge.
    assert all(placed[u] in rows[placed[v]] for u,v in edges)


def main():
    all_flags = list(product((0,1), repeat=6))
    configs = [((0,0),(0,0),(0,0)), ((1,0),(0,0),(0,0)), ((0,1),(0,0),(0,0)),
               ((0,0),(0,1),(0,0)), ((1,2),(3,1),(0,2)), ((8,0),(0,9),(2,3))]
    rng=Random(331729)
    configs += [tuple((rng.randrange(12),rng.randrange(12)) for _ in range(3)) for _ in range(12)]
    certs = copies = 0
    for ix, lengths in enumerate(configs):
        n=33+sum(s+r for s,r in lengths)
        hosts=[]
        for mode in range(4):
            rows=host(n+17,mode,1000*ix+mode)
            hosts.append((rows,local_order(rows)))
        for flags in all_flags:
            plan, edges = create(flags,lengths)
            certs+=1
            for rows, order in hosts:
                check_copy(plan, edges, rows, order)
                copies+=1
    print(f'{certs} exact labelled tree/packet comparisons; {copies} independently verified embeddings at n+17.')


if __name__=='__main__':
    main()
