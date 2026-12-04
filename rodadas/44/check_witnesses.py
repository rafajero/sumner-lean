"""Independently check each 24-vertex witness against the stored one- and two-pivot budgets."""
import csv
from itertools import combinations
from pathlib import Path

HERE=Path(__file__).resolve().parent

def test(row):
    rows=[int(t,16) for t in row['host_outmasks_hex'].split()]; V=set(range(24))
    out=[{j for j in V if bits>>j&1} for bits in rows]
    assert len(rows)==24 and all(i not in out[i] and rows[i]<1<<24 for i in V)
    assert all((i in out[j])!=(j in out[i]) for i,j in combinations(V,2))
    d=[len(s) for s in out]; assert list(map(int,row['witness_scores'].split()))==d
    assert min(min(j,23-j) for j in d)<int(row['k'])
    singles=[tuple(map(int,w.split('/'))) for w in row['in_out_by_pivot'].split()]
    miss=[min(max(0,a-(23-s),b-s) for s in d) for a,b in singles]
    assert min(miss)>0 and miss==list(map(int,row['missing_by_pivot'].split()))
    doubles=[tuple(map(int,t.split(':')[1].split('/'))) for t in row['four_costs_by_arc'].split()]
    actual=[100]*len(doubles)
    for x in V:
        for y in out[x]:
            ext=V-{x,y}; P=[ext-out[x],ext&out[x],ext-out[y],ext&out[y]]
            masks=[s for n in range(1,5) for s in combinations(range(4),n)]
            exact=[len(set.union(*(P[i] for i in s))) for s in masks]
            cheap=[22 if (0 in s and 1 in s) or (2 in s and 3 in s) else max(len(P[i]) for i in s) for s in masks]
            for j,costs in enumerate(doubles):
                demand=[sum(costs[i] for i in s) for s in masks]
                assert any(t>v for t,v in zip(demand,cheap))
                actual[j]=min(actual[j],max(0,max(t-v for t,v in zip(demand,exact))))
    assert actual==list(map(int,row['exact_hall_shortage_by_arc'].split()))

if __name__=='__main__':
    with (HERE/'arc_gaps.csv').open() as f: rows=list(csv.DictReader(f))
    for r in rows:test(r)
    print(f'{len(rows)} complete tournaments, 276 arcs per tournament, all pivot deficits and exact Hall unions verified.')
