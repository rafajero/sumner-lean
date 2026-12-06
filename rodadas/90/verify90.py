"""Finite certificates for R90. Python 3, standard library only."""
from itertools import combinations, permutations
from collections import Counter

P = set(range(7))
def base(x,y):
    return (y-x)%7 in (1,2,4)
def table(n,arc):
    rows = [{j for j in range(n) if arc(i,j)} for i in range(n)]
    assert all(i not in r for i,r in enumerate(rows))
    assert all((j in rows[i]) != (i in rows[j]) for i,j in combinations(range(n),2))
    return rows
def reserves(rows,j):
    return [set(z) for z in combinations(range(len(rows)),2*j)
            if all(i in z or len(r.intersection(z)) >= j for i,r in enumerate(rows))]
def orbit(z):
    return {tuple(sorted((a*(x%7)+b)%7+7*(x//7) for x in z))
            for a in (1,2,4) for b in P}
rows7=table(7,base)
rows14=table(14,lambda x,y:base(x%7,y%7) if x%7!=y%7 else x<y)
def classes(rows,j):
    zs=reserves(rows,j)
    group={min(orbit(z)):len(orbit(z)) for z in zs}
    assert sum(group.values())==len(zs)
    assert all(set(u) in zs for z in zs for u in orbit(z))
    return group
print('Four-site orbit representatives and sizes:',classes(rows14,2))
# A whole fiber maps to a whole fiber: the first and last sites have distinct
# scores 7, 6 and identical orientation outside their fiber. The automorphisms
# of the seven-site quotient are exactly the 21 affine permutations.
assert sum(all(base(i,j)==base(f[i],f[j]) for i,j in combinations(range(7),2))
           for f in permutations(range(7)))==21
assert all(sum(rows14[i]==(rows14[j]|{j}) for j in range(7,14))==1 for i in P)

# All labeled regular order-seven tournaments with pair coverage are relabelings
# of the displayed base. Regularity was proved in Lean in R87.
def encoding(rows):
    return sum((j in rows[i])<<k for k,(i,j) in enumerate(combinations(range(7),2)))
isos={encoding([{j for j in P if base(f[i],f[j])} for i in range(7)]) for f in permutations(range(7))}
def regular(i,rows):
    if i==7:
        if all(rows[a]&rows[b] for a,b in combinations(P,2)):
            yield encoding(rows)
        return
    need=3-len(rows[i])
    if not 0<=need<=6-i:return
    for wins in combinations(range(i+1,7),need):
        ext=[row.copy() for row in rows]
        ext[i].update(wins)
        for j in range(i+1,7):
            if j not in wins:ext[j].add(i)
        yield from regular(i+1,ext)
assert set(regular(0,[set() for _ in P]))==isos and len(isos)==240
# Equality: all remaining external sites beat every original site. Hence a
# six-set with five originals is automatically safe for each remaining site.
triples=[set(z) for z in combinations(P,3) if all(r.intersection(z) for r in rows7)]
shapes=[s for s in combinations(triples,3) if set.union(*s)==P]
assert len(triples)==len(shapes)==7
low=1000
for shape in shapes:
    for bits in range(8):
        rows=[r|{7+i for i,s in enumerate(shape) if a not in s} for a,r in enumerate(rows7)]
        rows += [s.copy() for s in shape]
        for i,(a,b) in enumerate(combinations(range(7,10),2)):
            if bits>>i&1:rows[a].add(b)
            else:rows[b].add(a)
        candidates=[z for z in reserves(rows,3) if len(z&P)==5]
        low=min(low,len(candidates))
        assert candidates
print('Equality: 240 labeled bases, 7 triple configurations x 8 tournaments; minimum five-plus-one reserves:',low)
six=classes(rows14,3)
print('Six-site orbit representatives and sizes:',six)
assert Counter({s:sum(k for z,k in six.items() if len(set(z)-P)==s) for s in range(3,7)})=={3:7,4:21,5:21,6:7}

def inner(b,d):
    if {b,d}=={0,4}:return b==0
    return (d-b)%6 in (1,2) or ((d-b)%6==3 and b<d)
def host(x,y):
    i,b=divmod(x,6);j,d=divmod(y,6)
    return base(i,j) if i!=j else inner(b,d)
rows=table(42,host)
V=set(range(42))
reverse=[{j for j in V if i in rows[j]} for i in V]
def weights(k,total):
    if k==0:
        if total==0:yield ()
        return
    for s in range(min(6,total)+1):
        for rest in weights(k-1,total-s):yield (s,)+rest
# For each occupancy of a fiber, maximize its minimum number of legal internal
# neighbors over ALL subsets of that size. These choices are independent.
for b,R in enumerate((rows,reverse)):
    B=[{j for j in P if 6*j in R[6*i]} for i in P]
    fiber=set(range(6))
    best=[max(min((len(R[x].intersection(z)) for x in fiber-set(z)),default=6)
              for z in combinations(fiber,k)) for k in range(7)]
    assert best==[0,0,1,2,3,4,6]
    counts=[]
    for j in range(1,6):
        count=0
        for w in weights(7,2*j):
            count+=1
            assert any(k<6 and best[k]+sum(w[t] for t in B[i])<j for i,k in enumerate(w))
        counts.append(count)
    print('Sign',b,'profiles excluded at j=1..5:',counts)
tree=[(i+1,i) if i%2==0 else (i,i+1) for i in range(11)]
tree += [(0,j) for j in range(12,17)]+[(j,11) for j in range(17,22)]
full=[4,20,2,38,18,23,33,25,30,22,34,6,17,8,15,27,9,0,39,40,28,26]
incoming=Counter(b for a,b in tree); outgoing=Counter(a for a,b in tree)
assert all(incoming[i]!=1 and outgoing[i]!=1 for i in range(1,11))
assert sum(incoming[i]==1 and outgoing[i]==0 for i in range(22))==5
assert sum(outgoing[i]==1 and incoming[i]==0 for i in range(22))==5
def reachable(R,vs):
    reached={min(vs)}
    while True:
        enlarged=reached|set.union(*(R[x]&vs for x in reached))
        if enlarged==reached:return reached==vs
        reached=enlarged
for deleted in [set()]+[{v} for v in V]:
    assert all(reachable(R,V-deleted) for R in (rows,reverse))
A={v for v in V if len(reverse[v])>=22}; B={v for v in V if len(rows[v])>=22}
assert len(A)==len(B)==7 and not A&B
for i,j in combinations(V,2):
    assert rows[i]&rows[j]&A and reverse[i]&reverse[j]&B
pairs=set()
for k in P:
    h=[(z+6*k)%42 for z in full]
    assert len(set(h))==22 and all(h[b] in rows[h[a]] for a,b in tree)
    pairs.add((h[0],h[11]))
assert {a for a,b in pairs}==A and {b for a,b in pairs}==B
print('22-vertex tree embeds at all seven eligible sites per sign. Host scores:',Counter(map(len,rows)))
