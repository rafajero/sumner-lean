"""Identify all mixed pivots with the four branch profiles of the six round-60 bases."""
import argparse
import csv
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '57'))
from leaf_catalog import graph, merged, normalized, split_at
from make_pilot import tree

LEDGER_SHA256 = 'af993c0ae0541227762a835ced0b332d875709715a5a3fdca5c09a84374afb2d'


def seed_rows():
    return list(map(json.loads, (HERE.parent / '53' / 'records.jsonl').read_text().splitlines()))


def outside_from_ledger(path):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == LEDGER_SHA256
    original = {r['id'] for r in seed_rows()}
    rows = [r for r in map(json.loads, data.splitlines()) if r['method'] == 'adaptive-packing']
    assert len(rows) == 492 and original <= {r['id'] for r in rows}
    return [{'id': r['id'], 'arcs': r['arcs']} for r in rows if r['id'] not in original]


def sides_at(t, p, b):
    sides = split_at(t, p)
    opposite, growing = sides[1-b], sides[b]
    sizes = tuple(sorted(len(c[0]) for c in growing))
    if not opposite or not sizes or sizes[-1] < 2 or any(len(c[0]) != 1 for c in opposite):
        return None
    return len(opposite), sizes


def selected():
    old = {r['id']: r for r in seed_rows()}
    with (HERE.parent / '60' / 'one_site_per_seed.csv').open() as stream:
        six = [(old[r['mat_id']], int(r['pivot']), int(r['outgoing'])) for r in csv.DictReader(stream)
               if r['certificate'] == 'mixed']
    profiles = {sides_at(tree(r), p, b) for r, p, b in six}
    assert len(six) == 6 and None not in profiles and len(profiles) == 4
    with (HERE / 'adaptive_outside.csv').open() as stream:
        outside = list(csv.DictReader(stream))
    assert len(outside) == len({r['id'] for r in outside}) == 420 and not old.keys() & {r['id'] for r in outside}
    matches = []
    eligible = Counter()
    for row in outside:
        t = tree(row)
        for p in t[0]:
            for b in (0, 1):
                signature = sides_at(t, p, b)
                if signature:
                    eligible[row['id']] += 1
                    if signature in profiles:
                        matches.append((row, p, b))
    return six, matches, (len(outside), len(eligible), sum(eligible.values()))


def template(row, p, b):
    """Orient growth outward; index the forest first and keep its original labels for transport."""
    base = tree(row)
    t = base if b else graph(base[0], [(v, u) for u, v in base[1]])
    opposite, growing = split_at(t, p)
    F = merged(growing)
    leaves = sorted(c[0][0] for c in opposite)
    assert len(leaves) == sum(len(c[0]) for c in opposite)
    roots = [i for i, v in enumerate(F[0]) if (p, v) in t[1]]
    return F[0], normalized(F), roots, leaves


def pruned(F, roots, j):
    """Centred tree with j extra outgoing leaves. The pivot has label zero."""
    f = len(F[0])
    return graph(range(1+f+j), [(1+u, 1+v) for u, v in F[1]]
                 + [(0, 1+i) for i in roots] + [(0, 1+f+i) for i in range(j)])


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ledger', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.ledger:
        rows = outside_from_ledger(args.ledger)
        if args.write:
            with (HERE / 'adaptive_outside.csv').open('w') as stream:
                writer = csv.DictWriter(stream, ('id','arcs'), lineterminator='\n')
                writer.writeheader()
                writer.writerows(rows)
        else:
            with (HERE / 'adaptive_outside.csv').open() as stream:
                assert rows == list(csv.DictReader(stream))
    six, others, screen = selected()
    print('original locations', len(six), 'outside screened/eligible trees/eligible sites', screen,
          'matching locations', len(others), 'on trees', len({r['id'] for r, _, _ in others}))
