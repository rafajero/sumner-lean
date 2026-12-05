"""Check all four-site reserves, including actual embeddings of the pruned labelled tree."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "82"))
from verify_moves import new_host, prev

HOST = new_host()
ALL = (1 << 32) - 1
OUT = [sum(1 << y for y in row) for row in HOST]
IN = [ALL ^ row ^ (1 << x) for x, row in enumerate(OUT)]
LABELS = tuple(x for x in range(17) if x not in (12, 13))
EDGES = [(LABELS.index(u), LABELS.index(v)) for u, v in prev.ARCS if u in LABELS and v in LABELS]
ADJ = [[] for _ in LABELS]
for u, v in EDGES:
    ADJ[u].append((v, OUT))
    ADJ[v].append((u, IN))

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def pruned_copy(ext, x, y):
    """Injective induced-domain backtracking; only required directed edges constrain a copy."""
    allowed = [ext] * len(LABELS)
    used = [-1] * len(LABELS)
    def assign(i, v, domains):
        if not ((domains[i] >> v) & 1):
            return None
        used[i] = v
        remain = [d & ~(1 << v) for d in domains]
        remain[i] = 0
        for j, table in ADJ[i]:
            if used[j] < 0:
                remain[j] &= table[v]
            elif not ((table[v] >> used[j]) & 1):
                return None
        return remain
    def search(d, todo):
        if not todo:
            return tuple(used)
        i = min(todo, key=lambda j: (d[j].bit_count(), -len(ADJ[j])))
        for v in bits(d[i]):
            fields = assign(i, v, d)
            if fields is not None:
                copy = search(fields, todo - {i})
                if copy is not None:
                    return copy
            used[i] = -1
        return None
    a, b = LABELS.index(2), LABELS.index(6)
    first = assign(a, x, allowed)
    if first is None:
        return None
    second = assign(b, y, first)
    if second is None:
        return None
    return search(second, set(range(len(LABELS))) - {a, b})

def check_witness(copy, S, x, y):
    assert len(copy) == len(set(copy)) == 15 and not set(copy).intersection(S)
    assert copy[LABELS.index(2)] == x and copy[LABELS.index(6)] == y
    assert all(copy[v] in HOST[copy[u]] for u,v in EDGES)
    assert not any(x in HOST[a] and y in HOST[b] for a,b in permutations(S,2))

def arm(root, center, pool):
    """Each side of the pruned tree consists of two directed two-edge paths."""
    for j in bits(OUT[root] & IN[center] & pool):
        after_j = pool ^ (1 << j)
        for i in bits(OUT[root] & after_j):
            after_i = after_j ^ (1 << i)
            for end in bits(OUT[i] & after_i):
                used = (1 << j) | (1 << i) | (1 << end)
                room = pool ^ used
                if (room & OUT[end]).bit_count() >= 2 and (room & IN[end]):
                    yield used,end

def disjoint_choices(rows):
    if not rows:
        return True
    head, *rest = sorted(rows,key=int.bit_count)
    return any(disjoint_choices([m & ~(1<<v) for m in rest]) for v in bits(head))

def by_symmetry(ext, x, y):
    """Independent recognition: two disjoint arms meeting at a sink plus six leaves."""
    if (ext & OUT[x]).bit_count() > (ext & OUT[y]).bit_count():
        x,y = y,x
    free = ext ^ ((1<<x) | (1<<y))
    for center in bits(free):
        pool = free ^ (1<<center)
        if not (OUT[x]&IN[center]&pool and OUT[y]&IN[center]&pool):
            continue
        for sites,u in arm(x,center,pool):
            for other,v in arm(y,center,pool ^ sites):
                room = pool ^ sites ^ other
                rows = [OUT[u],OUT[u],IN[u],OUT[v],OUT[v],IN[v]]
                if disjoint_choices([m & room for m in rows]):
                    return True
    return False


def run():
    stats = Counter()
    sample = {}
    bank = {}
    for reserve in combinations(range(32), 4):
        mask = sum(1 << a for a in reserve)
        outside = ALL ^ mask
        pred = {x: IN[x] & mask for x in bits(outside)}
        empty = [x for x in pred if not pred[x]]
        if not empty:
            singles = {}
            for x, p in pred.items():
                if p.bit_count() == 1:
                    singles.setdefault(p, []).append(x)
            bad = [(x,y) for group in singles.values() for x,y in permutations(group,2)]
        else:
            bad = [(x,y) for x in empty for y in pred if x != y]
            bad += [(y,x) for x,y in bad] + [(x,y) for x,p in pred.items() if p.bit_count()==1
                                              for y,q in pred.items() if x!=y and p==q]
        if not bad:
            result = 'all outside pairs'
        else:
            for x,y in bad:
                saved = next((c for m,c in bank.get((x,y),()) if not (m & mask)), None)
                if saved is None:
                    saved = pruned_copy(outside,x,y)
                    if saved is None:
                        continue
                    bank.setdefault((x,y),[]).append((sum(1<<v for v in saved),saved))
                check_witness(saved,reserve,x,y)
                result = 'counterexample copy'
                break
            else:
                # The second recognizer has no shared search state or branching rule.
                assert all(not by_symmetry(outside,x,y) for x,y in {tuple(sorted(k)) for k in bad})
                result = 'only realizable pairs'
        stats[result] += 1
        sample.setdefault(result,reserve)
    print('All 35,960 four-site reserves:',dict(stats))
    print('First reserve in each class:',sample)
    assert stats == {'all outside pairs':1190,'only realizable pairs':167,'counterexample copy':34603}
    return stats

if __name__ == '__main__':
    run()
