"""Exact finite checks for the R90 host. No random searches."""
from itertools import combinations, product

def arc(i, j):
    a, b = divmod(i, 6)
    c, d = divmod(j, 6)
    if a != c:
        return (c-a) % 7 in (1, 2, 4)
    if {b, d} == {0, 4}:
        return b == 0
    return (d-b) % 6 in (1, 2) or (d-b) % 6 == 3 and b < d

V = set(range(42))
def scores(p, q, used):
    a = {x for x in V-used if arc(p, x)}
    b = {x for x in V-used if arc(x, q)}
    return len(a), len(b), len(a | b)

def spine(ps, qs):
    # Simultaneously legal for each of the listed endpoint choices.
    blocked = set(ps + qs)
    def extend(path):
        if len(path) == 10:
            return path
        for x in sorted(V-blocked-set(path)):
            if not path and not all(arc(x,p) for p in ps):
                continue
            if path and not (arc(path[-1],x) if len(path)%2 else arc(x,path[-1])):
                continue
            if len(path)==9 and not all(arc(q,x) for q in qs):
                continue
            result = extend(path+[x])
            if result is not None:
                return result
    return extend([])

def check(path):
    assert len(set(path)) == 12
    assert all(arc(path[i+1],path[i]) if i%2==0 else arc(path[i],path[i+1]) for i in range(11))
    a,b,u = scores(path[0],path[-1],set(path))
    assert a>=8 and b>=8 and u>=16

if __name__ == '__main__':
    all_scores = [scores(p,q,{p,q}) for p,q in product(V,repeat=2) if p!=q]
    minima = tuple(map(min,zip(*all_scores)))
    assert minima == (18,18,26)
    print('Ordered distinct endpoints:',len(all_scores),'endpoint-excluded minima:',minima)
    base = [4,20,2,38,18,23,33,25,30,22,34,6]
    for k in range(7):
        path = [(i+6*k)%42 for i in base]
        check(path)
        assert scores(path[0],path[-1],set(path)) == (17,15,25)
    print('R90 rotations: 7 x (17,15,25); arbitrary spine lower bounds: (8,8,16)')
    parents = list(range(4,42,6))
    others = list(range(0,42,6))
    pairs = set()
    for switch_left in (True,False):
        count = 0
        for fixed in others if switch_left else parents:
            for alt in combinations(parents if switch_left else others,2):
                ps,qs = (list(alt),[fixed]) if switch_left else ([fixed],list(alt))
                interior = spine(ps,qs)
                assert interior is not None
                for p,q in product(ps,qs):
                    check([p,*interior,q])
                    pairs.add((p,q))
                count += 1
        assert count == 147
        print('Common ten internal images for single-parent switches:',count,'left' if switch_left else 'right')
    assert pairs == set(product(parents,others))
    print('All 49 joint endpoint pairs realized.')
