"""Check the cycle criterion against independent vertex-by-vertex choices."""
from itertools import combinations, permutations, product


def components(f, g):
    (lost,) = set(f) - set(g)
    (new,) = set(g) - set(f)
    before, after = (*f, new), (*g, lost)
    turn = tuple(before.index(v) for v in after)
    groups = {}
    for i in range(len(turn)):
        if i in groups:
            continue
        j = i
        while j not in groups:
            groups[j] = i
            j = turn[j]
    return [groups[i] for i in range(len(f))], groups[len(f)]


def dependencies(edges, host, f, g, part):
    out = set()
    for i, j in edges:
        a, b = part[i], part[j]
        if a != b and (g[i], f[j]) not in host:
            out.add((a, b))
        if a != b and (f[i], g[j]) not in host:
            out.add((b, a))
    return out


def inspect(edges, host, f, g):
    def legal(h):
        return all((h[i], h[j]) in host for i, j in edges)

    assert legal(f) and legal(g)
    part, chain = components(f, g)
    blocks = sorted({*part, chain})
    force = dependencies(edges, host, f, g, part)
    needed = {chain}
    while True:
        new = {b for a, b in force if a in needed} - needed
        if not new:
            break
        needed.update(new)
    valid = []
    images = set()
    for mask in product((False, True), repeat=len(blocks)):
        kept = {a for a, bit in zip(blocks, mask) if bit}
        if chain not in kept:
            continue
        h = tuple(g[i] if a in kept else f[i] for i, a in enumerate(part))
        assert set(h) == set(g) and len(set(h)) == len(h)
        assert legal(h) == all(a not in kept or b in kept for a, b in force)
        if legal(h):
            valid.append(kept)
            images.add(h)
    brute = {h for h in product(*zip(f, g)) if set(h) == set(g) and legal(h)}
    assert images == brute and set.intersection(*valid) == needed and needed in valid
    return needed, chain, force


def all_small():
    f = tuple(range(4))
    pairs = list(combinations(range(5), 2))
    paths = [tuple((i+1, i) if bit else (i, i+1) for i, bit in enumerate(bits))
             for bits in product((False, True), repeat=3)]
    count = forced = 0
    for bits in product((False, True), repeat=len(pairs)):
        host = {(v, u) if bit else (u, v) for (u, v), bit in zip(pairs, bits)}
        for edges in paths:
            if not all((f[i], f[j]) in host for i, j in edges):
                continue
            for g in permutations((1, 2, 3, 4)):
                if not all((g[i], g[j]) in host for i, j in edges):
                    continue
                needed, chain, _ = inspect(edges, host, f, g)
                count += 1
                forced += needed != {chain}
    assert count and 0 < forced < count
    print(f"All 1024 labelled five-vertex tournaments, eight orientations of a four-vertex path, "
          f"and 24 target maps tested: {count} legal pairs, {forced} requiring a cycle for that pair.")


def two_cycles():
    f, g = tuple(range(6)), (6, 2, 1, 4, 3, 5)
    edges = ((0, 1), (1, 3), (5, 0), (5, 2), (5, 4))
    arcs = {(h[i], h[j]) for h in (f, g) for i, j in edges}
    arcs |= {(1, 6), (0, 2), (3, 2), (1, 4)}
    for i, j in combinations(range(7), 2):
        if (j, i) not in arcs:
            arcs.add((i, j))
    assert len(arcs) == 21
    needed, chain, force = inspect(edges, arcs, f, g)
    assert chain == 0 and force == {(0, 1), (1, 3)} and needed == {0, 1, 3}
    print("Seven-vertex tournament: the open chain forces cycle (1,2), which forces cycle (3,4).")


if __name__ == "__main__":
    all_small()
    two_cycles()
