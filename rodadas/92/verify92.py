"""Python 3, no dependencies. Labels run through consecutive fibers."""
from itertools import combinations

sizes = (4, 4, 4, 4, 4, 4, 18)
labels = [(i, k) for i, n in enumerate(sizes) for k in range(n)]
V = set(range(len(labels)))
base = [{(i+d) % 7 for d in (1, 2, 4)} for i in range(7)]

def arc(x, y):
    i, k = labels[x]
    j, l = labels[y]
    if i != j:
        return j in base[i]
    distance = (l-k) % sizes[i]
    return distance > 0 and (2*distance < sizes[i] or
                              (2*distance == sizes[i] and k < l))

rows = [{y for y in V if arc(x,y)} for x in range(42)]
rev = [{y for y in V if arc(y,x)} for x in range(42)]

def reaches(S, edges):
    seen = {min(S)}
    while True:
        new = seen | (set.union(*(edges[x] for x in seen)) & S)
        if new == seen:
            return seen == S
        seen = new

def profiles(i, total):
    if i == len(sizes):
        if total == 0:
            yield ()
        return
    for k in range(min(sizes[i],total)+1):
        for tail in profiles(i+1, total-k):
            yield (k,*tail)

def residual():
    assert all(not arc(x,x) for x in V)
    assert all(arc(x,y) != arc(y,x) for x,y in combinations(V,2))
    for d in [set()] + [{x} for x in V]:
        assert reaches(V-d,rows) and reaches(V-d,rev)
    assert any(len(r) not in (20,21) for r in rows)
    for i in range(7):
        fiber = {x for x in V if labels[x][0] == i}
        assert reaches(fiber,rows) and reaches(fiber,rev)
    for j in range(1,6):
        count = 0
        for k in profiles(0,2*j):
            count += 1
            for sign in (True,False):
                # In a strong fiber, some outsider misses at least one
                # of k selected sites whenever 0 < k < size.
                def fails(i):
                    ext = sum(k[b] for b in range(7)
                              if (b in base[i] if sign else i in base[b]))
                    return k[i]<sizes[i] and ext+max(0,k[i]-1)<j
                assert any(fails(i) for i in range(7))
        print('No uniform reserve, both directions:',j,count,'profiles')

def spine(f):
    return len(set(f)) == 12 and all(arc(f[i+1],f[i]) if i%2==0
                else arc(f[i],f[i+1]) for i in range(11))

def pools(f):
    free = V-set(f)
    return free & rows[f[0]], free & rev[f[-1]]

def sig(f):
    a,b = pools(f)
    return (len(a),len(b),len(a|b))

def extends(f):
    a,b,u = sig(f)
    return a>=5 and b>=5 and u>=10

def check(f, expected):
    assert spine(f) and sig(f)==(5,5,9)
    neutral = V-set(f)-set.union(*pools(f))
    raw = rows[f[0]]|rev[f[-1]]
    degree = []
    for i in range(1,11):
        if f[i] in raw:
            R = rev if i%2 else rows
            degree.append(len(neutral&R[f[i-1]])+len(neutral&R[f[i+1]]))
    stats = []
    for indices in (range(1,11),[0],[11]):
        legal = []
        wins = []
        for i in indices:
            for w in sorted(V-set(f)):
                g = f.copy()
                g[i] = w
                if spine(g):
                    legal.append((i,w))
                    if extends(g):
                        wins.append((i,w))
                        a,b = pools(g)
                        # Check actual leaf placements, independently of Hall.
                        assert any(len(b-set(first))>=5 for first in combinations(a,5))
        stats.append((len(legal),len(wins)))
        print('Legal, improving, first repair:',len(legal),len(wins),wins[:1])
    print('Neutral sites, maximum compatible-degree sum:',len(neutral),max(degree))
    assert (stats,max(degree))==expected

if __name__=='__main__':
    residual()
    check([14,38,3,15,1,0,11,2,8,21,23,16], ([(86,46),(14,10),(10,7)],38))
    check([13,6,22,17,39,18,21,15,16,14,1,23], ([(47,0),(7,6),(20,19)],21))
