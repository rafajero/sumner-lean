"""Emit the labelled Lean proofs for the 38 old rows, sharing identical subgraphs."""
import argparse
from functools import cache
from pathlib import Path

from classify_pivots import complement, cost, degree_cut, directed_path, evaluate, forest, graph, requirements, rows, split_at

HERE = Path(__file__).resolve().parent


def normalized(t):
    vertices, arcs = t
    rank = {v:i for i,v in enumerate(vertices)}
    return graph(range(len(vertices)), [(rank[u],rank[v]) for u,v in arcs])


def merged(parts):
    return graph([u for t in parts for u in t[0]], [arc for t in parts for arc in t[1]])


def components(t):
    vertices, arcs = t
    adj = {u:set() for u in vertices}
    for u,v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    rest = set(vertices)
    parts = []
    while rest:
        start = min(rest)
        group = [start]
        rest.remove(start)
        for u in group:
            for v in sorted(adj[u] & rest):
                rest.remove(v)
                group.append(v)
        pool = set(group)
        parts.append(graph(group, [e for e in arcs if e[0] in pool]))
    return tuple(parts)


def lean_list(items):
    return '[' + ', '.join(items) + ']'


def roles(vertices, left, right, center=None):
    loc = {v:f'.inl {j}' for j,v in enumerate(left)}
    for j,v in enumerate(right):
        loc[v] = f'.inr {j}' if center is None else f'.inr (.inl {j})'
    if center is not None:
        loc[center] = '.inr (.inr ())'
    return '(' + lean_list([loc[v] for v in vertices]) + ').get'


def generate():
    output = ['import Sumner_PivotPieces', '',
              'namespace SumnerLocal.ThreeArmBounds.Pivot.Ledger', 'open SinkExtension', '',
              '/- Generated from the 38 labelled rows of round 32. Each role map and',
              'each original edge is checked in the kernel. Rebuild with make_certificates.py. -/', '']
    numbers = {}

    def declare(t):
        assert t == normalized(t)
        if t not in numbers:
            numbers[t] = len(numbers)
            edges = lean_list([f'({u},{v})' for u,v in t[1]])
            output.append(f'def g{numbers[t]} : Edges {len(t[0])} := {edges}')
        return numbers[t]

    @cache
    def rule(t, x):
        idx = declare(t)
        ls,rs = split_at(t,x)
        L, R = merged(ls), merged(rs)
        bl,br = prove(normalized(L)), prove(normalized(R))
        i,j = declare(normalized(L)), declare(normalized(R))
        p,q = requirements(t,x)
        name = f'rule{idx}at{x}'
        output.extend([f'def {name} : Rule (edge g{idx}) :=',
            f'  labelled_rule g{idx} g{i} g{j} {roles(t[0],L[0],R[0],x)}',
            f'    {p} {q} (by exact @{bl}) (by exact @{br}) (by decide) (by decide)', ''])
        return name

    @cache
    def prove(t):
        idx = declare(t)
        name = f'piece{idx}'
        parts = components(t)
        n = len(t[0])
        if not t[1] or len(parts)==1 and directed_path(t) is not None:
            order = t[0] if not t[1] else directed_path(t)
            rank = '(' + lean_list([str(order.index(v)) for v in t[0]]) + ').get'
            output.extend([f'theorem {name} : Universal (edge g{idx}) {n} :=',
                           f'  linear g{idx} {rank} (by decide) (by decide)', ''])
        elif len(parts)>1:
            first = min(range(len(parts)), key=lambda j:max(cost(parts[j]), len(parts[j][0])+forest(parts[:j]+parts[j+1:])))
            left = parts[first]
            tail = parts[:first]+parts[first+1:]
            right = merged(tail)
            bl,br = prove(normalized(left)), prove(normalized(right))
            i,j = declare(normalized(left)), declare(normalized(right))
            output.extend([f'theorem {name} : Universal (edge g{idx}) {forest(parts)} :=',
                f'  combine_pieces g{idx} g{i} g{j} {roles(t[0],left[0],right[0])}',
                f'    {cost(left)} {forest(tail)} (by exact @{bl}) (by exact @{br}) (by decide) (by decide)', ''])
        else:
            pivot = min(t[0], key=lambda x:degree_cut(*requirements(t,x)))
            cert = rule(t,pivot)
            output.extend([f'theorem {name} : Universal (edge g{idx}) {cost(t)} :=',
                           f'  single {cert}', ''])
        return name

    for row,(_,t) in zip(evaluate(), rows(), strict=True):
        number, n, _, _, target, one, M, _, used, _, _ = row
        assert t == normalized(t)
        idx = declare(t)
        roots = [int(x) for x in used.split()]
        certs = [rule(t,x) for x in roots]
        pairs = [requirements(t,x) for x in roots]
        A = complement(M,pairs)
        collection = '(' + lean_list(certs) + ' : List (Rule (edge g'+str(idx)+'))).get'
        output.extend([f'/-- Row {number} of remaining.csv. Sumner asks for {target} vertices. -/',
                       f'theorem case{number:02} : Universal (edge g{idx}) {M} :='])
        if len(certs)==1 and degree_cut(*pairs[0])==M:
            output.append(f'  single {certs[0]}')
        else:
            windows = [(a,b) for a in range(M+1) for b in range(M+1)
                       if degree_cut(a,b)<=M and all(d<b or d+a>=M for d in A)]
            if windows:
                a,b = min(windows,key=lambda w:(sum(w),w))
                output.extend([f'  by_window {collection} {M} {a} {b}',
                               '    (by decide) (by decide)'])
            else:
                output.extend([f'  by_search {collection} {M} {lean_list(list(map(str,A)))}',
                               '    (by decide) (by decide)'])
        output.append('')
    output.append('end SumnerLocal.ThreeArmBounds.Pivot.Ledger')
    return '\n'.join(output)+'\n'


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--check',action='store_true')
    mode.add_argument('--write',action='store_true')
    args=parser.parse_args()
    dest=HERE/'Sumner_PivotCases.lean'
    src=generate()
    if args.write:
        dest.write_text(src)
    else:
        assert dest.read_text()==src
        print('All 38 labelled Lean certificates match the census inputs.')
