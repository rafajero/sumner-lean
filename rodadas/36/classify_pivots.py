"""Apply the verified rules to the 38 specific rows left outside in round 32."""
import argparse
import csv
from functools import lru_cache
from io import StringIO
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def graph(vertices, arcs):
    return tuple(sorted(vertices)), tuple(sorted(arcs))


def directed_path(t):
    vertices, arcs = t
    succ = dict(arcs)
    incoming = {v for _, v in arcs}
    if len(succ) != len(arcs) or len(incoming) != len(arcs):
        return None
    [v] = set(vertices) - incoming
    order = [v]
    while v in succ:
        v = succ[v]
        order.append(v)
    assert len(order) == len(vertices)
    return order


@lru_cache(None)
def split_at(t, x):
    vertices, arcs = t
    adj = {u: set() for u in vertices}
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    sides = [[], []]
    for y in sorted(adj[x]):
        block = [y]
        seen = {x, y}
        for u in block:
            for v in sorted(adj[u] - seen):
                seen.add(v)
                block.append(v)
        pool = set(block)
        sides[int((x, y) in arcs)].append(graph(block, [(u,v) for u,v in arcs if u in pool and v in pool]))
    return tuple(tuple(side) for side in sides)


def degree_cut(a, b):
    return max(0, 2*a-1) + max(0, 2*b-1) + 1


@lru_cache(None)
def cost(t):
    if directed_path(t) is not None:
        return len(t[0])
    return min(degree_cut(*requirements(t, x)) for x in t[0])


@lru_cache(None)
def forest(parts):
    if not parts:
        return 0
    # Try every first piece and reuse the tail state. No disjoint host blocks
    # of the full piece budgets are reserved.
    return min(max(cost(t), len(t[0]) + forest(parts[:j] + parts[j+1:])) for j,t in enumerate(parts))


def requirements(t, x):
    return tuple(forest(side) for side in split_at(t, x))


def complement(M, pairs):
    return tuple(d for d in range(M) if not any(b <= d and d+a < M for a,b in pairs))


@lru_cache(None)
def possible(M, allowed):
    # Boolean dynamic program over the length and sum of prefixes of sorted
    # scores. Allowing a second occurrence of the same score is essential.
    states = {(0, 0)}
    for d in allowed:
        for j in range(M):
            for used, total in tuple(states):
                if used == j and (j+1)*j <= 2*(total+d) <= M*(M-1):
                    states.add((j+1, total+d))
    return (M, M*(M-1)//2) in states


@lru_cache(None)
def possible_rec(M, allowed):
    @lru_cache(None)
    def walk(r, lower, j, s):
        if not r:
            return 2*s == M*(M-1)
        return any(d>=lower and (j+1)*j<=2*(s+d) and walk(r-1,d,j+1,s+d) for d in allowed)
    return walk(M, 0, 0, 0)


def rows():
    with (HERE.parent / '32' / 'remaining.csv').open() as f:
        for row in csv.DictReader(f):
            n = int(row['n'])
            arcs = [tuple(map(int, token.split('>'))) for token in row['arcs'].split()]
            yield row, graph(range(n), arcs)


def evaluate():
    results = []
    for index,(row,t) in enumerate(rows(), 1):
        n = len(t[0])
        pairs = {x: requirements(t,x) for x in t[0]}
        unique = sorted(set(pairs.values()))
        best_one = min(degree_cut(a,b) for a,b in unique)
        def succeeds(M, selected):
            allowed = complement(M, selected)
            a = possible(M,allowed)
            assert a == possible_rec(M,allowed)
            return not a
        cutoff = next(M for M in range(n,best_one+1) if succeeds(M,unique))
        single = any(succeeds(cutoff,[pair]) for pair in unique)
        pairs_used = list(unique)
        for pair in unique:
            other = [v for v in pairs_used if v != pair]
            if succeeds(cutoff, other):
                pairs_used = other
        roots = [next(x for x,p in pairs.items() if p == w) for w in pairs_used]
        assert succeeds(cutoff,pairs_used)
        results.append((index,n,row['arcs'],int(row['best_shared_order']),2*n-2,best_one,cutoff,
                        int(single),' '.join(map(str,roots)),
                        ' '.join(f'{a}/{b}' for a,b in pairs_used),
                        ' '.join(map(str,complement(cutoff,pairs_used)))))
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    records = evaluate()
    assert len(records) == 38
    buf = StringIO()
    out = csv.writer(buf,lineterminator='\n')
    out.writerow(('row32','order','arcs','old_shared','sumner','best_one_pivot_degree_bound',
                  'best_union','one_pivot_suffices_at_best_union','roots','in_out_budgets','avoiding_scores'))
    out.writerows(records)
    dest = HERE / 'pivot_cases.csv'
    if args.write:
        dest.write_text(buf.getvalue())
    else:
        assert dest.read_text() == buf.getvalue()
        print('Reproduced all published rows of the 38-case pivot census.',flush=True)
        subprocess.run([sys.executable,str(HERE / 'make_certificates.py'),'--check'],check=True)
    print(f'{sum(r[6]<=r[4] for r in records)}/38 at Sumner or better; '
          f'{sum(r[6]<r[4] for r in records)} strictly below Sumner; '
          f'{sum(not r[7] for r in records)} require multiple pivots at their best tested order.')
