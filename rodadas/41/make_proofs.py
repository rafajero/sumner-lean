"""Emit labelled Lean certificates for the 13 remaining rows of the round-38 census."""
import argparse
import csv
import sys
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / '36'))
from make_certificates import components, lean_list, merged, normalized, roles
from classify_pivots import complement, cost, degree_cut, directed_path, forest, graph, requirements, split_at


class Certificates:
    def __init__(self):
        self.lines = ['import Sumner_DeferredTwelve', '',
                      'namespace SumnerLocal.ThreeArmBounds.Pivot.DeferredCases',
                      'open SinkExtension', '',
                      '/- Generated from the labelled arc lists in round 38. -/', '']
        self.graphs = {}

    def declare(self, t):
        assert t == normalized(t)
        if t not in self.graphs:
            name = f'g{len(self.graphs)}'
            self.graphs[t] = name
            arcs = lean_list([f'({u},{v})' for u,v in t[1]])
            self.lines.append(f'def {name} : Edges {len(t[0])} := {arcs}')
        return self.graphs[t]

    @cache
    def rule(self,t,x):
        g = self.declare(t)
        incoming,outgoing = split_at(t,x)
        left,right = merged(incoming),merged(outgoing)
        L,R = normalized(left),normalized(right)
        proofL,proofR = self.prove(L),self.prove(R)
        p,q = requirements(t,x)
        where = roles(t[0],left[0],right[0],x)
        name = f'{g}at{x}'
        self.lines.extend([f'def {name} : Rule (edge {g}) :=',
            f'  labelled_rule {g} {self.declare(L)} {self.declare(R)} {where}',
            f'    {p} {q} (by exact @{proofL}) (by exact @{proofR}) (by decide) (by decide)', ''])
        return name

    @cache
    def prove(self,t):
        g = self.declare(t)
        n = len(t[0])
        parts = components(t)
        name = 'bound'+g
        path = directed_path(t) if len(parts)==1 else None
        if not t[1] or path is not None:
            seq = path if path is not None else t[0]
            order = lean_list([str(seq.index(v)) for v in t[0]])
            body = [f'linear {g} ({order}).get (by decide) (by decide)']
            budget = n
        elif len(parts)==1:
            x = min(t[0],key=lambda u: degree_cut(*requirements(t,u)))
            body = [f'single {self.rule(t,x)}']
            budget = cost(t)
        else:
            def score(j):
                return max(cost(parts[j]),len(parts[j][0])+forest(parts[:j]+parts[j+1:]))
            j = min(range(len(parts)),key=score)
            left,tail = parts[j],parts[:j]+parts[j+1:]
            right = merged(tail)
            L,R = normalized(left),normalized(right)
            bl,br = self.prove(L),self.prove(R)
            where = roles(t[0],left[0],right[0])
            body = [f'combine_pieces {g} {self.declare(L)} {self.declare(R)} {where}',
                    f'  {cost(left)} {forest(tail)} (by exact @{bl}) (by exact @{br}) (by decide) (by decide)']
            budget = forest(parts)
        self.lines.extend([f'theorem {name} : Universal (edge {g}) {budget} :=',
                           *['  '+s for s in body],''])
        return name

    def case(self, idx, row):
        arcs = [tuple(map(int,token.split('>'))) for token in row['arcs'].split()]
        t = graph(range(12),arcs)
        g = self.declare(t)
        pairs = [requirements(t,x) for x in t[0]]
        assert tuple(map(int,row['scores_outside_all_intervals'].split())) == complement(22,pairs)
        sink = min((x for x,(i,o) in enumerate(pairs) if o==0),key=lambda x:pairs[x][0])
        source = min((x for x,(i,o) in enumerate(pairs) if i==0),key=lambda x:pairs[x][1])
        assert pairs[sink][0]<=14 and pairs[source][1]<=14
        low,high = self.rule(t,sink),self.rule(t,source)
        adj = [[] for _ in t[0]]
        for u,v in arcs:
            adj[u].append(v)
            adj[v].append(u)
        root = 0
        parent,depth = {root:root},{root:0}
        todo = [root]
        for u in todo:
            for v in adj[u]:
                if v not in parent:
                    todo.append(v)
                    parent[v],depth[v] = u,depth[u]+1
        groups = [[v for v in adj[root] if len(adj[v])==1 and ((root,v) in arcs)==b] for b in (False,True)]
        direction = len(groups[1])>len(groups[0])
        leaves = sorted(groups[direction])[:3]
        assert len(leaves)==3 and len(todo)==12
        L = '{'+', '.join(map(str,leaves))+'}'
        number = f'{idx:02}'
        cert = 'root'+number
        self.lines.extend([f'noncomputable def {cert} : Rooting (edge {g}) :=',
            f'  ⟨0,({lean_list([str(parent[i]) for i in t[0]])}).get,',
            f'    ({lean_list([str(depth[i]) for i in t[0]])}).get,rfl,by decide,by decide,by decide⟩',
            '',f'/-- Round-38 residual {idx}, with the original twelve labels. -/',
            f'theorem case{number} : Universal (edge {g}) 22 :=',
            f'  Deferred.twelve {cert} {L} {str(direction).lower()} (by decide) (by decide)',
            f'    (by decide) (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide) {low} {high} (by decide) (by decide) (by decide) (by decide)',''])
        return (idx,g,sink,*pairs[sink],source,*pairs[source],
                'out' if direction else 'in',' '.join(map(str,leaves)),row['arcs'])


def generate():
    with (HERE.parent/'38'/'shallow_witnesses.csv').open() as f:
        rows = [r for r in csv.DictReader(f) if r['pivot_verdict']=='outside']
    assert len(rows)==15
    writer = Certificates()
    records = [writer.case(i,row) for i,row in enumerate(rows[2:],3)]
    writer.lines.append('end SumnerLocal.ThreeArmBounds.Pivot.DeferredCases')
    from io import StringIO
    buf=StringIO()
    out=csv.writer(buf,lineterminator='\n')
    out.writerow(('residual','lean_graph','sink','sink_in','sink_out','source','source_in','source_out',
                  'leaf_direction','leaves','original_arcs'))
    out.writerows(records)
    return {'Sumner_Thirteen.lean':'\n'.join(writer.lines)+'\n','certificates.csv':buf.getvalue()}

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--write',action='store_true')
    mode.add_argument('--check',action='store_true')
    args=ap.parse_args()
    for name,s in generate().items():
        if args.write:
            (HERE/name).write_text(s)
        elif (HERE/name).read_text()!=s:
            raise ValueError(name)
    print('Reconstructed 13 labelled trees, two pivot rules and three deferred leaves for each.')
