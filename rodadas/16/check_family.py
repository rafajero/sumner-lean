"""Independent path DP on small hosts and direct edge checks on 23-vertex witnesses."""
from itertools import combinations
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def make_host(n, forward):
    rows = [0] * n
    for i, j in combinations(range(n), 2):
        src, dst = (i, j) if forward(i, j) else (j, i)
        rows[src] |= 1 << dst
    return rows


def best_private_successors(rows):
    n = len(rows)
    full = (1 << n) - 1
    pred = [full ^ (1 << i) ^ rows[i] for i in range(n)]
    ends = [0] * (1 << n)
    best = [-1] * n
    for mask in range(1, 1 << n):
        k = mask.bit_count() - 1
        for tip in bits(mask):
            rest = mask ^ (1 << tip)
            if not rest or ends[rest] & pred[tip]:
                ends[mask] |= 1 << tip
                best[k] = max(best[k], (rows[tip] & ~mask).bit_count())
    return best


def check_small():
    count = 0
    for n in range(1, 7):
        minimum = [n] * n
        edges = n * (n - 1) // 2
        for code in range(1 << edges):
            flags = iter(bool(code & (1 << j)) for j in range(edges))
            rows = make_host(n, lambda i, j: next(flags))
            minimum = list(map(min, minimum, best_private_successors(rows)))
        expected = [(n - k) // 2 for k in range(n)]
        if minimum != expected:
            raise ValueError((n, minimum, expected))
        count += 1 << edges
    print(f"All {count} labelled tournaments of orders 1 through 6 checked for all path lengths.")


# Label order: h,u,v,g,p,c,y,a,b,w, then the five leaves entering h.
TREE = [(0,1),(1,2),(2,3),(4,3),(4,5),(3,6),(7,5),(8,5),(5,9)]
TREE += [(i,0) for i in range(10,15)]


def witness(rows):
    vertices = range(len(rows))
    def arc(i, j):
        return bool(rows[i] & (1 << j))
    for h in vertices:
        leaves = [i for i in vertices if arc(i,h)][:5]
        pool = [i for i in vertices if arc(h,i)]
        if len(leaves) != 5 or len(pool) < 7:
            continue
        for u in pool:
            for v in pool:
                if not arc(u,v):
                    continue
                marks = [g for g in pool if g != u and arc(v,g)][:3]
                if len(marks) < 3:
                    continue
                free = set(vertices) - set([h,u,v] + leaves)
                for g in marks:
                    for p in free - {g}:
                        if not arc(p,g):
                            continue
                        for c in free - {g,p}:
                            if not arc(p,c):
                                continue
                            for y in free - {g,p,c}:
                                if not arc(g,y):
                                    continue
                                remaining = free - {g,p,c,y}
                                ins = [z for z in remaining if arc(z,c)]
                                outs = [z for z in remaining if arc(c,z)]
                                if len(ins) >= 2 and outs:
                                    return [h,u,v,g,p,c,y,*ins[:2],outs[0],*leaves]
    raise ValueError("missing 15-vertex witness")


def check_example():
    rng = Random(1615)
    cases = [make_host(23, lambda i, j: True),
             make_host(23, lambda i, j: j - i <= 11)]
    cases.extend(make_host(23, lambda i, j: rng.getrandbits(1)) for _ in range(256))
    for rows in cases:
        f = witness(rows)
        if len(f) != 15 or len(set(f)) != 15:
            raise ValueError("repeated or missing vertex")
        if any(not (rows[f[i]] & (1 << f[j])) for i,j in TREE):
            raise ValueError("missing tree arc")
    print("15-vertex example: 14 arcs and injectivity verified on 258 hosts of order 23 (transitive, cyclic, 256 seeded random).")


if __name__ == "__main__":
    check_small()
    check_example()
