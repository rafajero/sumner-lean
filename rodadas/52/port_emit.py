"""Emit labelled Lean proofs for tree and forest bounds and fixed-arc rules."""
from functools import cache
from itertools import permutations
from port_search import (bound, components, cuts, directed_path, graph, groups, merged,
                         normalized, option, req, select, split_at)
from make_certificates import lean_list, roles

PORTS = ('(false,false)', '(false,true)', '(true,false)', '(true,true)')


def vector(items):
    return '(' + lean_list([str(i) for i in items]) + ').get'


def four(items):
    return '(PortOrder.four ' + ' '.join(map(str, items)) + ')'


def rule_list(names, kind, g):
    return '(' + lean_list(list(names)) + f' : List ({kind} (edge {g}))).get'


def forward_edges(edges):
    return lean_list([f'({a},{b})' for a, b in edges])


def choose_single(qs, M, desired):
    hit = [{z for z in desired if b <= z < M-a} for a, b in qs]
    if set().union(*hit) != set(desired):
        return None
    return select(hit)


@cache
def small_maps(t, M):
    extra = [(i, j) for i in range(M) for j in range(i+2, M)]
    maps = {}
    for f in permutations(range(M), len(t[0])):
        pos, neg = 0, 0
        for u, v in t[1]:
            a, b = f[u], f[v]
            if b == a+1:
                continue
            if a == b+1:
                break
            bit = 1 << extra.index(tuple(sorted((a, b))))
            if a < b:
                pos |= bit
            else:
                neg |= bit
        else:
            masks = frozenset(x for x in range(1 << len(extra)) if x & pos == pos and not x & neg)
            maps.setdefault(masks, f)
    order = list(maps)
    selected = select(order)
    assert set.union(set(), *(order[i] for i in selected)) == set(range(1 << len(extra)))
    return extra, [maps[order[i]] for i in selected]


class Writer:
    def __init__(self):
        self.blocks = []
        self.graphs = {}
        self.num_arcs = 0
        self.num_growth = 0

    def put(self, *lines):
        self.blocks.append('\n'.join(lines))

    def declare(self, t):
        assert normalized(t) == t
        if t not in self.graphs:
            g = f'g{len(self.graphs)}'
            self.graphs[t] = g
            self.put(f'def {g} : Edges {len(t[0])} := {forward_edges(t[1])}')
        return self.graphs[t]

    @cache
    def pivot(self, t, x):
        g = self.declare(t)
        left, right = cuts(t, x)
        l, r = self.declare(left), self.declare(right)
        a, b = req(t, x)
        bl, br = self.prove(left), self.prove(right)
        oldleft, oldright = (merged(c) for c in split_at(t, x))
        name = f'{g}p{x}'
        self.put(f'def {name} : Rule (edge {g}) :=',
                 f'  labelled_rule {g} {l} {r} {roles(t[0], oldleft[0], oldright[0], x)}',
                 f'    {a} {b} (by exact @{bl}) (by exact @{br}) (by decide) (by decide)')
        return name

    @cache
    def pair(self, t, x, y, order, need):
        g = self.declare(t)
        raw = groups(t, x, y)
        parts = [normalized(v) for v in raw]
        names = [self.declare(v) for v in parts]
        proofs = [self.prove(v) for v in parts]
        size = [len(v[0]) for v in parts]
        costs = [bound(v) for v in parts]
        assigned = {x: '.inl false', y: '.inl true'}
        for j, branch in enumerate(raw):
            for i, v in enumerate(branch[0]):
                assigned[v] = f'.inr ⟨{PORTS[j]},({i} : Fin {size[j]})⟩'
        assert set(assigned) == set(t[0]) and len(set(assigned.values())) == len(t[0])
        tag = f'a{self.num_arcs}'
        self.num_arcs += 1
        F = '(PortOrder.forests '+' '.join(names)+')'
        role = tag+'roles'
        self.put(f'noncomputable def {role} : Fin {len(t[0])} → AdaptiveReserve.Nodes (fun p => Fin ({four(size)} p)) :=',
                 '  '+vector(assigned[i] for i in t[0]))
        self.put(f'noncomputable def {tag} : PortOrder.Rule (edge {g}) :=',
                 f'  PortOrder.labelled {g} {four(size)} {four(costs)} {four(need)}',
                 f'    {F} (PortOrder.four_bounds '+' '.join(names)+' ' +
                 ' '.join('(by exact @'+f+')' for f in proofs)+')',
                 f'    {role} (by decide)',
                 f'    (fun e he => of_decide_eq_true (List.all_eq_true.mp (show {g}.all (fun e =>',
                 f'      decide (AdaptiveReserve.Arc id (fun p => edge ({F} p)) ({role} e.1) ({role} e.2)))=true by decide) e he))',
                 '    '+lean_list([PORTS[i] for i in order])+' (by decide) (by decide) (by decide) (by decide)')
        return tag

    def cross(self, t, M, plan):
        g = self.declare(t)
        one, many = plan
        ps = rule_list([self.pivot(t, i) for i in one], 'Rule', g)
        ars = rule_list([self.pair(t, *p) for p in many], 'PortOrder.Rule', g)
        return [f'PortOrder.by_crossing {ps} {ars} {M} {M//2} (by decide) (by decide) (by decide)']

    def growth(self, t, M, route):
        g = self.declare(t)
        qs = [req(t, i) for i in t[0]]
        rev, lo, hi, (root, steps) = route
        T = graph(t[0], [(v, u) for u, v in t[1]]) if rev else t
        G = self.declare(T)
        n = len(t[0])
        grade = [M//2 if i == root else 0 for i in t[0]]
        idx = vector([0]*n)
        singleton = graph(range(1), [])
        sg = self.declare(singleton)
        cert = self.prove(singleton)
        name = f'middle{self.num_growth}'
        self.num_growth += 1
        gr = name+'grade'
        self.put(f'noncomputable def {gr} : Fin {n} → ℕ := {vector(grade)}')
        self.put(f'theorem {name} : PortOrder.Middle (edge {G}) {M} {lo} {hi} := by',
                 '  intro R ht deg',
                 f'  apply ScoreSeed.run (edge {G}) {gr} {M} {lo} {hi} '+'{'+str(root)+'}',
                 '    '+lean_list([f'({v},{u},{str(b).lower()},0)' for v, u,
                                  b, _ in steps])+' (by decide) R ht deg',
                 f'  exact ScoreSeed.start (edge {G}) (edge {sg}) {gr} '+'{'+str(root)+'} '+idx,
                 f'    1 {M//2} {hi} (by exact @{cert}) (by decide) (by decide) (by decide)',
                 '    R ht (fun v => (deg v).2) (by decide) (by decide)')
        l, h = (M-1-hi, M-1-lo) if rev else (lo, hi)
        needed = choose_single(qs, M, [i for i in range(M) if i < l or h < i])
        assert needed is not None
        ps = rule_list([self.pivot(t, i) for i in needed], 'Rule', g)
        cond = f'(PortOrder.turn_middle (D:=edge {g}) (E:=edge {G}) (by decide) {name} (by decide))' if rev else name
        return [f'ScoreSeed.by_scores {ps} {M} {l} {h} (by decide) {cond}']

    @cache
    def prove(self, t):
        g = self.declare(t)
        M, kind, route = option(t)
        if kind == 'line':
            p = directed_path(t) if t[1] else t[0]
            body = [f'linear {g} {vector([p.index(i) for i in t[0]])} (by decide) (by decide)']
        elif kind == 'union':
            ps = components(t)
            left = ps[route]
            right = merged(ps[:route]+ps[route+1:])
            L, R = normalized(left), normalized(right)
            l, r = self.declare(L), self.declare(R)
            bl, br = self.prove(L), self.prove(R)
            body = [f'combine_pieces {g} {l} {r} {roles(t[0], left[0], right[0])}',
                    f'  {bound(L)} {bound(R)} (by exact @{bl}) (by exact @{br}) (by decide) (by decide)']
        elif kind == 'small':
            extra, maps = small_maps(t, M)
            body = [f'PortSmall.certified {g} {forward_edges([(i, i+1) for i in range(M-1)])} {forward_edges(extra)}',
                    '  '+lean_list([vector(f) for f in maps])+' (by decide) (by decide) (by decide)']
        elif kind == 'window':
            _, a, b, roots = route
            ps = rule_list([self.pivot(t, i) for i in roots], 'Rule', g)
            body = [f'by_window {ps} {M} {a} {b} (by decide) (by decide)']
        elif kind == 'pair':
            body = self.cross(t, M, route)
        elif kind == 'growth':
            body = self.growth(t, M, route)
        else:
            raise ValueError(kind)
        name = 'bound'+g
        self.put(f'theorem {name} : Universal (edge {g}) {M} :=', *['  '+s for s in body])
        return name


def file_text(imports, namespace, blocks):
    head = '\n'.join('import '+k for k in imports)
    return head+'\n\nnamespace SumnerLocal.ThreeArmBounds.Pivot.'+namespace+'''
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

''' + '\n\n'.join(blocks)+'\n\nend SumnerLocal.ThreeArmBounds.Pivot.'+namespace+'\n'


def commit_outputs(path, files, write):
    for name, data in files.items():
        file = path/name
        if write:
            file.write_text(data)
        elif file.read_text() != data:
            raise ValueError(f'Certificado divergente: {name}')
