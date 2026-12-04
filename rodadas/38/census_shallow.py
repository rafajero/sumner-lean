"""Complete the order-11 and order-12 census with the unchanged round-32/36 rules."""
import argparse
import csv
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from io import StringIO
from pathlib import Path

HERE = Path(__file__).resolve().parent

def load(name, path):
    spec = spec_from_file_location(name, HERE.parent / path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

deep = load('census33', '33/census_deep.py')
pivot = load('rules36', '36/classify_pivots.py')
base = deep.base

@lru_cache(None)
def passes(M, pairs):
    outside = pivot.complement(M, pairs)
    exists = pivot.possible(M, outside)
    assert exists == pivot.possible_rec(M, outside)
    return not exists

def classify_shape(job):
    n, edges = job
    g = deep.underlying(n, edges)
    centers = deep.centers(g)
    core = sum(len(row) > 1 for row in g)
    expected = deep.oriented_count(g, centers)
    seen, exceptional = set(), []
    shared = 0
    for mask in range(1 << (n-1)):
        arcs = tuple((v,u) if mask & (1 << j) else (u,v) for j,(u,v) in enumerate(edges))
        adj = base.adjacency(n, arcs)
        code = min(base.code(adj,r) for r in centers)
        if code in seen:
            continue
        seen.add(code)
        roots = deep.root_choices(n, adj)
        margin = deep.margins(roots)[1]
        if margin >= 0:
            shared += 1
            continue
        # All root choices, including both orientations, are cross-checked on each miss.
        deep.certificates(n, arcs, roots, margin)
        t = pivot.graph(range(n), arcs)
        pairs = tuple(pivot.requirements(t, x) for x in range(n))
        distinct = tuple(sorted(set(pairs)))
        M = 2*n-2
        combined = passes(M,distinct)
        single = any(passes(M,(p,)) for p in distinct)
        assert combined or not single
        exceptional.append((n,core,code,base.arc_text(arcs),margin,
                            'single' if single else 'union' if combined else 'outside',
                            ' '.join(f'{a}/{b}' for a,b in pairs),
                            ' '.join(map(str,pivot.complement(M,distinct)))))
    assert len(seen) == expected
    assert shared + len(exceptional) == expected
    pivot.split_at.cache_clear()
    pivot.cost.cache_clear()
    pivot.forest.cache_clear()
    return core, expected, shared, exceptional

def table(header, rows):
    s=StringIO()
    w=csv.writer(s,lineterminator='\n')
    w.writerow(header)
    w.writerows(rows)
    return s.getvalue()

def run(jobs):
    shapes = [()]
    summary, examples = [], []
    with ProcessPoolExecutor(max_workers=jobs) as pool:
        for n in range(2,13):
            shapes = list(deep.next_shapes(shapes,n))
            if n < 11:
                continue
            tasks=[]
            deep_count=0
            for edges in shapes:
                g=deep.underlying(n,edges)
                if sum(len(row)>1 for row in g) <= 6:
                    tasks.append((n,edges))
                else:
                    deep_count += deep.oriented_count(g,deep.centers(g))
            grouped = {}
            for core, expected, shared, rows in pool.map(classify_shape,tasks,chunksize=1):
                counter=grouped.setdefault(core, Counter())
                counter.update({'shapes':1,'classes':expected,'shared':shared})
                counter.update(r[5] for r in rows)
                examples.extend(rows)
            total = sum(v['classes'] for v in grouped.values())
            assert total + deep_count == deep.DIRECTED[n]
            assert total == {11:77082,12:245272}[n]
            for core,c in sorted(grouped.items()):
                assert c['classes'] == c['shared']+c['single']+c['union']+c['outside']
                summary.append((n,core,*(c[k] for k in ('shapes','classes','shared','single','union','outside'))))
            sums = sum(grouped.values(), Counter())
            print(f"n={n}: {total} classes; shared={sums['shared']}, single={sums['single']}, "
                  f"union-only={sums['union']}, outside={sums['outside']}.",flush=True)
    assert len({(r[0],r[2]) for r in examples})==len(examples)
    return {'shallow_census.csv':table(('n','nonleaves','shapes','classes','shared','single','union_only','outside'), summary),
            'shallow_witnesses.csv':table(('n','nonleaves','canonical','arcs','shared_margin','pivot_verdict',
                                          'in_out_by_vertex','scores_outside_all_intervals'),sorted(examples))}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--check',action='store_true')
    parser.add_argument('--jobs',type=int,default=2)
    args=parser.parse_args()
    for name, content in run(args.jobs).items():
        if args.write:
            (HERE/name).write_text(content)
        elif (HERE/name).read_text()!=content:
            raise ValueError(name)
        print(name,sha256(content.encode()).hexdigest(),flush=True)
