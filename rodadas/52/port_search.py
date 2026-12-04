"""Find finite certificates for one-pivot and two-pivot tree embeddings.

The search only proposes labelled witnesses. Every selected rule, forest bound,
arc and injection is rechecked by the Lean files produced by port_emit.py.
"""
from functools import cache
from itertools import permutations
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE / '41'))
from make_proofs import components, degree_cut, directed_path, graph, merged, normalized, split_at


def select(sets):
    """Greedily cover their union. Break ties in the original order."""
    remaining = set().union(*sets)
    selected = []
    while remaining:
        pick = max(range(len(sets)), key=lambda i: len(sets[i] & remaining))
        selected.append(pick)
        remaining -= sets[pick]
    return tuple(selected)


def window(host_order, requirements):
    """Choose score bounds and single pivots covering every interior score."""
    hits = [set(range(outgoing, host_order - incoming)) for incoming, outgoing in requirements]
    covered = set().union(*hits)
    feasible = []
    for outgoing in range((host_order + 1) // 2 + 1):
        for incoming in range((host_order + 1) // 2 + 1):
            if degree_cut(incoming, outgoing) > host_order:
                continue
            scores = set(range(outgoing, host_order - incoming))
            if scores <= covered:
                roots = select([choices & scores for choices in hits])
                feasible.append((len(roots), incoming, outgoing, roots))
    return min(feasible, default=None)


@cache
def single_schedule(tree, host_order, low, high):
    """Grow a rooted tree in a score interval, accounting for previously used neighbors."""
    n = len(tree[0])
    threshold = host_order // 2
    if not n or high < threshold or low > high:
        return None
    adjacency = [[] for _ in tree[0]]
    for tail, head in tree[1]:
        adjacency[tail].append((head, True))
        adjacency[head].append((tail, False))
    for root in sorted(tree[0], key=lambda v: -len(adjacency[v])):
        parent = {root: None}
        queue = [root]
        for v in queue:
            for child, sign in adjacency[v]:
                if child not in parent:
                    parent[child] = (v, sign)
                    queue.append(child)

        @cache
        def walk(used):
            count = used.bit_count()
            if count == n:
                return ()
            for child in queue[1:]:
                vertex, outgoing = parent[child]
                if used & (1 << child) or not used & (1 << vertex):
                    continue
                available = host_order - 1 - high
                if outgoing:
                    available = max(low, threshold) if vertex == root else low
                opposite = sum(bool(used & (1 << v)) and sign != outgoing
                               for v, sign in adjacency[vertex])
                if count - opposite <= available:
                    tail = walk(used | (1 << child))
                    if tail is not None:
                        return ((child, vertex, outgoing, 0),) + tail
            return None

        steps = walk(1 << root)
        if steps is not None:
            return root, steps
    return None


def cuts(tree, vertex):
    return tuple(normalized(merged(group)) for group in split_at(tree, vertex))


@cache
def groups(tree, left, right):
    """Keep the four forests off the pivot arc, in left-in/out, right-in/out order."""
    return tuple(merged(tuple(piece for piece in group if other not in piece[0]))
                 for anchor, other in ((left, right), (right, left))
                 for group in split_at(tree, anchor))


@cache
def req(tree, vertex):
    return tuple(bound(forest) for forest in cuts(tree, vertex))


@cache
def sh(tree, left, right):
    return tuple((len(forest[0]), bound(normalized(forest))) for forest in groups(tree, left, right))


def ok(need, capacity):
    return all(cost <= room for cost, room in zip(need, capacity))


@cache
def orders(shape):
    """Discard placement orders whose four needs are dominated by another order."""
    feasible = []
    for order in permutations(range(4)):
        need = [0] * 4
        spent = 0
        for port in order:
            size, cost = shape[port]
            if cost:
                need[port] = spent + cost
            spent += size
        if any(ok(old, need) for _, old in feasible):
            continue
        feasible = [(previous, old) for previous, old in feasible if not ok(need, old)]
        feasible.append((order, tuple(need)))
    return tuple(feasible)


def limits(host_order, high, low):
    return host_order - 1 - high, high - 1, host_order - 2 - low, low


@cache
def choices(tree):
    return tuple((left, right, order, need) for left, right in tree[1]
                 for order, need in orders(sh(tree, left, right)))


def residual_scores(host_order, requirements):
    return [score for score in range(host_order)
            if not any(outgoing <= score < host_order - incoming for incoming, outgoing in requirements)]


def strategy(tree, host_order, requirements, preferred=None):
    """Cover score pairs on a crossing arc with labelled one- and two-pivot rules."""
    scores = residual_scores(host_order, requirements)
    k = host_order // 2
    remaining = {(high, low): limits(host_order, high, low) for high in scores for low in scores
                 if high >= k and low + k < host_order}
    plans = choices(tree)
    selected = []
    if preferred:
        middle = (k, k - 1) if host_order % 2 == 0 else (k, k)
        first = next((p for p in plans if p[:2] == preferred and ok(p[3], limits(host_order, *middle))), None)
        if first:
            selected.append(first)
            remaining = {pair: cap for pair, cap in remaining.items() if not ok(first[3], cap)}
    while remaining:
        pick = max(plans, key=lambda p: sum(ok(p[3], cap) for cap in remaining.values()))
        rest = {pair: cap for pair, cap in remaining.items() if not ok(pick[3], cap)}
        if len(rest) == len(remaining):
            return None
        selected.append(pick)
        remaining = rest
    leftover = {(high, low) for high in range(k, host_order) for low in range(host_order - k)
                if not any(ok(p[3], limits(host_order, high, low)) for p in selected)}
    hits = [{pair for pair in leftover if any(outgoing <= s < host_order - incoming for s in pair)}
            for incoming, outgoing in requirements]
    singles = select(hits)
    assert set().union(*(hits[i] for i in singles)) == leftover
    return singles, tuple(selected)


@cache
def smallok(tree, host_order):
    """Select short claims for which the finite Lean checker will verify explicit maps."""
    if host_order > 5:
        return False
    edges = [(i, j) for i in range(host_order) for j in range(i + 1, host_order)]
    masks = []
    for mapping in permutations(range(host_order), len(tree[0])):
        forward = reverse = 0
        for tail, head in tree[1]:
            i, j = mapping[tail], mapping[head]
            bit = 1 << edges.index(tuple(sorted((i, j))))
            if i < j:
                forward |= bit
            else:
                reverse |= bit
        masks.append((forward, reverse))
    return all(any(mask & forward == forward and not mask & reverse for forward, reverse in masks)
               for mask in range(1 << len(edges)))


@cache
def option(tree):
    """Find a certified upper bound and the data needed to replay its derivation."""
    n = len(tree[0])
    parts = components(tree)
    if not tree[1] or len(parts) == 1 and directed_path(tree) is not None:
        return n, 'line', None
    if len(parts) > 1:
        index = max(range(len(parts)), key=lambda i: bound(normalized(parts[i])) - len(parts[i][0]))
        first = parts[index]
        rest = merged(parts[:index] + parts[index + 1:])
        return max(bound(normalized(first)), len(first[0]) + bound(normalized(rest))), 'union', index
    requirements = [req(tree, vertex) for vertex in tree[0]]
    upper = min(degree_cut(a, b) for a, b in requirements)
    for host_order in range(n, upper + 1):
        interval = window(host_order, requirements)
        if interval:
            return host_order, 'window', interval
        if host_order <= 5 and smallok(tree, host_order):
            return host_order, 'small', None
        pairs = strategy(tree, host_order, requirements)
        if pairs is not None:
            return host_order, 'pair', pairs
        scores = residual_scores(host_order, requirements)
        if not scores:
            continue
        for reverse in (False, True):
            directed = graph(tree[0], [(v, u) for u, v in tree[1]]) if reverse else tree
            low, high = (host_order - 1 - scores[-1], host_order - 1 - scores[0]) if reverse else (scores[0], scores[-1])
            if high - low <= 7:
                schedule = single_schedule(directed, host_order, low, high)
                if schedule is not None:
                    return host_order, 'growth', (reverse, low, high, schedule)
    raise AssertionError(tree)


def bound(tree):
    return option(tree)[0]
