"""Independent finite checks using explicit arcs and concrete injective vertex maps."""

from itertools import permutations, product
from random import Random

rng = Random(280033)


def arm(outward=False, s=0, r=0):
    # Roles p,y,g,u1,u2,u3,x,c,a,b,z, followed by subdivision vertices.
    edges = [(0, 2), (1, 2), (2, 3), (4, 5), (0, 7), (8, 7), (9, 7), (7, 10)]
    edges.append((4, 6) if outward else (6, 4))
    last = 3
    for v in range(11, 11 + s):
        edges.append((last, v))
        last = v
    edges.append((last, 4))
    tip = 5
    for v in range(11 + s, 11 + s + r):
        edges.append((tip, v))
        tip = v
    return edges, tip


def host(n, mode):
    rows = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if mode == 0:
                forward = True
            elif mode == 1:
                forward = False
            elif mode == 2:
                forward = j - i <= n // 2
            elif mode == 3:
                a, b = 3 * i // n, 3 * j // n
                forward = a == b or (b - a) % 3 == 1
            else:
                forward = rng.randrange(2)
            u, v = (i, j) if forward else (j, i)
            rows[u] |= 1 << v
    return rows


def verify(rows, edges, image):
    if len(image) != len(edges) + 1 or len(set(image)) != len(image):
        raise ValueError("vertex count or injectivity")
    if any(not (rows[image[u]] >> image[v] & 1) for u, v in edges):
        raise ValueError("missing oriented edge")


def search(rows, edges, pool, root=None):
    """Assign independent literal labels; try the smallest remaining domain first."""
    count = len(edges) + 1
    adjacency = [[] for _ in range(count)]
    for i, j in edges:
        adjacency[i].append((j, True))
        adjacency[j].append((i, False))
    domains = [pool] * count
    if root is not None:
        i, x = root
        domains[i] &= 1 << x
    image = [-1] * count

    def visit(dom, remaining, available):
        if not remaining:
            verify(rows, edges, image)
            return tuple(image)
        i = min(remaining, key=lambda j: ((dom[j] & available).bit_count(), -len(adjacency[j])))
        choices = dom[i] & available
        rest = remaining - {i}
        while choices:
            bit = choices & -choices
            choices ^= bit
            x = bit.bit_length() - 1
            image[i] = x
            new = dom.copy()
            for j, outgoing in adjacency[i]:
                new[j] &= rows[x] if outgoing else ~rows[x]
            result = visit(new, rest, available ^ bit)
            if result is not None:
                return result
        image[i] = -1
        return None

    return visit(domains, set(range(count)), pool)


shorts = (arm(False), arm(True))


def two_models(rows, vertices, marks):
    """Return a common prescribed root and one witness per short-arm model."""
    pool = sum(1 << v for v in vertices)
    for z in sorted(marks, key=lambda v: (pool & rows[v]).bit_count()):
        copies = [search(rows, e, pool, (t, z)) for e, t in shorts]
        if all(f is not None for f in copies):
            return z, copies
    raise ValueError("could not root both shapes in this block")


def flip(edge, forward):
    return edge if forward else edge[::-1]


def combine(parts, links):
    edges = []
    start = 0
    tips = []
    for part, tip in parts:
        edges.extend((start + i, start + j) for i, j in part)
        tips.append(start + tip)
        start += len(part) + 1
    edges.extend((tips[i], tips[j]) for i, j in links)
    return edges


pairs = triples = extended = 0
for mode in range(8):
    rows = host(32, mode)
    for case in range(9):
        marks = list(range(26)) if case == 0 else rng.sample(range(32), 26)
        rest = sorted(set(range(32)) - set(marks))
        blocks = [marks[:13] + rest[:3], marks[13:] + rest[3:]]
        choices = [two_models(rows, block, set(block) & set(marks)) for block in blocks]
        for a, b, d in product(range(2), repeat=3):
            (x, xa), (y, yb) = choices
            if (rows[x] >> y & 1) != d:
                (x, xa), (y, yb) = choices[::-1]
            edges = combine([shorts[a], shorts[b]], [flip((0, 1), d)])
            image = xa[a] + yb[b]
            verify(rows, edges, image)
            if image[5] not in marks or image[16] not in marks:
                raise ValueError("both tips must lie in the original marked set")
            pairs += 1

    # A different construction for 33 in 64: solve the two links on the four
    # selected roots, then paste witnesses from three distinct blocks.
    rows = host(64, mode)
    blocks = [range(16*i, 16*(i+1)) for i in range(4)]
    choices = [two_models(rows, block, block) for block in blocks]
    for a, b, c, inner, side, outer in product(range(2), repeat=6):
        links = [flip((0, 1), inner), flip((2, side), outer)]
        for pick in permutations(range(4), 3):
            z = [choices[k][0] for k in pick]
            if all(rows[z[i]] >> z[j] & 1 for i, j in links):
                break
        else:
            raise ValueError("triangle of required orientation missing")
        pieces = [shorts[a], shorts[b], shorts[c]]
        edges = combine(pieces, links)
        image = sum((choices[j][1][t] for j, t in zip(pick, (a, b, c))), ())
        verify(rows, edges, image)
        triples += 1

for s, r in [(1, 0), (0, 1), (1, 2), (3, 1)]:
    n = 33 + s + r
    rows = host(2*n - 2, 4)
    for a, b, inner, side, outer in product(range(2), repeat=5):
        pieces = [shorts[a], shorts[b], arm(False, s, r)]
        edges = combine(pieces, [flip((0, 1), inner), flip((2, side), outer)])
        if len(edges) + 1 != n or search(rows, edges, (1 << len(rows)) - 1) is None:
            raise ValueError("extended third arm")
        extended += 1

print(f"{pairs} concrete pair embeddings, both tips marked, on 32 vertices.")
print(f"{triples} concrete triple embeddings on 64 vertices, all 64 labelled choices per host.")
print(f"{extended} embeddings with the third arm subdivided, at the stated host cutoff.")
