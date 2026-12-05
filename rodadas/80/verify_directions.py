"""Exact checks for four variations of the 17-vertex tree from round 77."""
from ast import literal_eval
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "77"))
from verify_double_cycle import ARCS, CORE, INNER, OUT, PARENTS, SITES, matching, reach, tournament

ROOM = SITES - set(CORE[1:])
NAMES = ("blocked_middle", "open_middle", "changing_witness", "common_witness")


def orient(host, u, v):
    assert u != v
    host[u].add(v)
    host[v].discard(u)


def choices(host, u, neighbours, domain=ROOM):
    for v in domain - {u}:
        orient(host, u, v) if v in neighbours else orient(host, v, u)


def make(name):
    host = tournament()
    choices(host, 8, set(range(14, 23)))
    if name in NAMES[:2]:
        choices(host, 1, {0, 9, 10, 11} if name == NAMES[0] else {0, 9, 10, 11, 15})
        choices(host, 0, {9})
        choices(host, 11, {9, 0})
        choices(host, 9, set())
        choices(host, 10, ROOM - {10})
        # The sole new legal intermediate in the blocked host can use 0 as
        # well as 9. Force the two outgoing leaf rows to compete with row 3.
        choices(host, 2, ROOM - {9, 11})
    elif name == NAMES[2]:
        choices(host, 1, {0, 9, 10})
        choices(host, 0, {9})
        choices(host, 9, {10, 11})
        choices(host, 10, {0, 12})
        choices(host, 2, ROOM - {9, 11})
        choices(host, 6, ROOM - {10, 12})
    else:
        choices(host, 1, {0, 9, 10})
        choices(host, 0, {9})
        choices(host, 9, {10})
        choices(host, 10, {0})
        orient(host, 2, 15)
    assert all((j in host[i]) != (i in host[j]) for i,j in combinations(range(32), 2))
    assert all(i not in host[i] for i in SITES)
    assert all(v in host[u] for u,v in INNER)
    return host


def legal(host):
    return {z for z in ROOM if z in host[1]}


def board(host, z):
    return [{v for v in ROOM - {z} if
             (v in host[z if p == 0 else p] if out else (z if p == 0 else p) in host[v])}
            for p, out in zip(PARENTS, OUT)]


def witnesses(rows):
    sets = {}
    for mask in range(1 << len(rows)):
        group = frozenset(i for i in range(len(rows)) if mask >> i & 1)
        neighbours = set().union(*(rows[i] for i in group))
        if len(neighbours) < len(group):
            sets[group] = len(group)-len(neighbours)
    return sets


def scores(rows):
    a, b, other = rows[0], rows[2], rows[3:]
    return (3 + matching(other), len(a) + 1 + matching([row-a for row in other]),
            len(b) + 2 + matching([row-b for row in other]), len(a|b))


def robust(host):
    trans = [{j for j in SITES if i in host[j]} for i in SITES]
    assert any(len(row) not in (15,16) for row in host)
    for deleted in [None, *range(32)]:
        live = SITES - {deleted}
        assert reach(min(live), live, host) == reach(min(live), live, trans) == live, deleted


def solve_leaves(rows):
    owner = {}
    def augment(i, seen):
        for v in sorted(rows[i] - seen):
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = i
                return True
        return False
    for i in sorted(range(len(rows)), key=lambda j:len(rows[j])):
        augment(i, set())
    if len(owner) == len(rows):
        return tuple(next(v for v,j in owner.items() if j==i) for i in range(len(rows)))
    return None


def full_copy(host):
    # Displace the terminal parent and, if needed, its unique core neighbour.
    for y in sorted((SITES-set(CORE[2:])) & host[2]):
        for z in sorted((SITES-set(CORE[2:])-{y}) & host[y]):
            g = (z, y, *CORE[2:])
            available = SITES-set(g)
            rows = [{v for v in available if (v in host[g[p]] if d else g[p] in host[v])}
                    for p,d in zip(PARENTS,OUT)]
            found = solve_leaves(rows)
            if found is not None:
                f = g+found
                assert len(set(f))==17 and all(f[v] in host[f[u]] for u,v in ARCS)
                return f
    raise AssertionError('no full copy found with only the adjacent pair mobile')


def analyze():
    source = Path(__file__).with_name("Sumner_DirectionData.lean").read_text()
    encoded = literal_eval(source.split("def rowsByModel : List (List ℕ) := ",1)[1].split("\ndef R ",1)[0])
    copies = literal_eval(source.split("def copies : List (List (Fin 32)) := ",1)[1].split("\n\nend ",1)[0])
    for index,name in enumerate(NAMES):
        host = make(name)
        assert encoded[index]==[sum(1<<v for v in row) for row in host]
        robust(host)
        actual = {}
        deficient = {}
        for z in sorted(legal(host)):
            rows = board(host, z)
            vals = scores(rows)
            m = matching(rows)
            assert min(vals) == m == 8 - max(witnesses(rows).values(), default=0)
            actual[z] = (m, vals)
            deficient[z] = set(witnesses(rows))
        mid = {v for v in ROOM if v in host[10] and 9 in host[v]}
        common = set.intersection(*deficient.values())
        print(name, 'legal and (rank, scores)', actual, 'intermediates', len(mid),
              'legal intermediates', sorted(mid & legal(host)), 'common Hall sets', sorted(map(sorted,common)))
        assert actual[0][0] == 7
        if name in NAMES[:2]:
            assert actual[9][1][1] < 8 and actual[10][1][2] < 8 and len(mid)==22
            gains = {v for v in mid & legal(host) if actual[v][0] > 7}
            assert gains == ({15} if name==NAMES[1] else set()), gains
        else:
            assert all(vals[0]==7 and vals[1][0]>=8 and vals[1][1]<8<=vals[1][2] for vals in actual.values())
            assert bool(common) == (name == NAMES[3])
        embedding=full_copy(host)
        assert list(embedding)==copies[index]
        print('full embedding:',embedding)


def previous_families():
    from itertools import product
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "72"))
    import verify_exchange as prior
    screened = legal_moves = admitted_failures = 0
    for wide, narrow in product((False, True), repeat=2):
        for states in product(range(3), repeat=len(prior.TEST_SITES)):
            allowed = {v for v, s in zip(prior.TEST_SITES, states) if s}
            ends = {v for v, s in zip(prior.TEST_SITES, states) if s==2}
            _, h = prior.variant(wide, allowed, ends, narrow)
            if not prior.round_profile(h):
                continue
            screened += 1
            initial = prior.pools_at(h, 0, 1, 9, SITES-set(prior.CORE))
            target = prior.grouped_rank(initial)+1
            if target>7:
                continue
            for q, neighbour, group in ((0,1,0),(9,8,2)):
                domain = SITES-(set(prior.CORE)-{q})
                for z in domain:
                    if (neighbour not in h[z] if q==0 else z not in h[neighbour]):
                        continue
                    free = domain-{z}
                    at = prior.pools_at(h, z if q==0 else 0, 1, z if q==9 else 9, free)
                    other = list(at)
                    other[group] = 0
                    a = prior.DEMANDS[group]
                    A = prior.mask(h[z] & free)
                    B = prior.mask(free)-A
                    out = A.bit_count()+prior.grouped_rank([v & ~A for v in other])
                    inn = B.bit_count()+a+prior.grouped_rank([v & ~B for v in other])
                    total = a+prior.grouped_rank(other)
                    assert min(out,inn,total,len(free))==prior.grouped_rank(at)
                    legal_moves += 1
                    if total>=target and min(out,inn)<target:
                        assert out<target<=inn
                        admitted_failures+=1
    assert screened==1943
    print('R72:',screened,'eligible hosts;',legal_moves,'legal terminal placements with target <= 7;',
          admitted_failures,'directional failures under both global gates, all outgoing.')
    base = tournament()
    twin = [r.copy() for r in base]
    for z in range(12,32):
        orient(twin,z,1)
    totals = []
    for h in (base,twin):
        for q, neighbour in ((0,1),(8,7)):
            count = 0
            for z in (SITES-(set(CORE)-{q})) & h[neighbour]:
                g = list(CORE)
                g[q]=z
                free=SITES-set(g)
                rows=[{u for u in free if (u in h[g[p]] if b else g[p] in h[u])} for p,b in zip(PARENTS,OUT)]
                assert matching(rows)==(7 if z==q else 8)
                count+=z!=q
            totals.append(count)
    assert totals==[23,23,3,23]
    print('R77 original/Twin: every new legal destination succeeds for either terminal parent:',totals)



if __name__=='__main__':
    analyze()
    previous_families()
