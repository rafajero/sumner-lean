"""Reconstruct both sides of every labelled corner and pruned transport."""
import ast
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
GRAPHS = re.compile(r'^def (\w+) : Edges (\d+) := (\[[^\n]*\])$', re.M)
CORNER = re.compile(r'theorem s\d+r(\d+)t(\d+) : Universal \(PendantPivot.Growth \(edge (\w+)\) (\d+) (true|false) ')
PRUNED = re.compile(r'theorem s\d+pruned .*?Universal \(PendantPivot.Forward \(edge (\w+)\) \{(\d+)\} j\)', re.S)
TARGET = re.compile(r'SingleCatalog\.placed (?:_ ){1,5}([\w.]+) \(Sum\.elim')
DIRECTION = re.compile(r'\) (true|false) \(by decide\) \(by decide\)')
VECTORS = re.compile(r'\((\[[\d, ]*\])\)\.get')


def graph_index():
    index = {}
    for folder in sorted(HERE.parent.iterdir()):
        if not folder.name.isdigit() or not 41 <= int(folder.name) <= 62:
            continue
        for path in sorted(folder.glob('Sumner_*.lean')):
            s = path.read_text()
            ns = re.search(r'^namespace SumnerLocal\.ThreeArmBounds\.Pivot\.(\w+)\s*$', s, re.M)
            if not ns:
                continue
            for name, n, edges in GRAPHS.findall(s):
                key = name if ns[1] == 'SingleBranchCases' else ns[1] + '.' + name
                graph = int(n), set(ast.literal_eval(edges))
                assert key not in index or index[key] == graph, key
                index[key] = graph
    return index


def corner_edges(match, graphs):
    r, t, name, p, outgoing = match.groups()
    old, arcs = graphs[name]
    r, t, p = int(r), int(t), int(p)
    side = outgoing == 'true'
    added = {(p, old+j) if side else (old+j, p) for j in range(t)}
    added |= {(old+t+j, p) if side else (p, old+t+j) for j in range(r)}
    return old+r+t, arcs | added


def pruned_edges(match, graphs, t):
    name, x = match.groups()
    order, arcs = graphs[name]
    edges = {(u+1, v+1) for u, v in arcs} | {(0, int(x)+1)}
    edges.update((0, order+1+j) for j in range(t))
    return 1+order+t, edges


def transports(text, graphs):
    """Yield the original line and the reversal implied by its literal vertex map."""
    for block in text.split('\n\n'):
        corner = CORNER.match(block)
        pruned = PRUNED.match(block)
        if not corner and not pruned:
            continue
        index = 0
        for line in block.splitlines():
            target = TARGET.search(line)
            if not target:
                continue
            vectors = [ast.literal_eval(v) for v in VECTORS.findall(line)]
            if corner:
                size, arcs = corner_edges(corner, graphs)
                assert len(vectors) == 3
                mapping = sum(vectors, [])
            else:
                size, arcs = pruned_edges(pruned, graphs, index)
                assert len(vectors) == 2 and len(vectors[1]) == index
                mark = int(re.search(r'Option\.elim · (\d+)', line)[1])
                mapping = [mark] + vectors[0] + vectors[1]
            m, edges = graphs[target[1]]
            assert size == len(mapping) == len(set(mapping))
            assert all(0 <= v < m for v in mapping)
            image = {(mapping[u], mapping[v]) for u, v in arcs}
            direct = image <= edges
            reverse = {(v, u) for u, v in image} <= edges
            assert direct != reverse, (block.splitlines()[0], target[1])
            direction = DIRECTION.search(line)
            assert direction
            yield ('corner' if corner else 'pruned'), line, direction, reverse
            index += 1
        assert index == 1 if corner else index > 0


def flat_maps(text, graphs):
    pattern = r'LeafCertificates\.relabel ([\w.]+) ([\w.]+) \((\[[\d, ]*\])\)\.get (true|false)'
    for source, target, vector, flag in re.findall(pattern, text):
        n, source_edges = graphs[source]
        m, target_edges = graphs[target]
        f = ast.literal_eval(vector)
        assert len(f) == len(set(f)) == n and all(0 <= j < m for j in f)
        image = {(f[v], f[u]) if flag == 'true' else (f[u], f[v]) for u, v in source_edges}
        assert image <= target_edges, (source, target)
        yield source, target


def check():
    graphs = graph_index()
    flat = 0
    counts = {'corner': 0, 'pruned': 0}
    for path in sorted(HERE.glob('Sumner_SingleLayer*.lean')):
        text = path.read_text()
        flat += sum(1 for _ in flat_maps(text, graphs))
        for kind, line, direction, reverse in transports(text, graphs):
            assert (direction[1] == 'true') == reverse, (path.name, line[:100])
            counts[kind] += 1
    print('Verified all literal transport maps:', counts['corner'], 'finite corners and', counts['pruned'], 'pruned trees.')
    assert flat == 1827
    print('Also verified', flat, 'reused labelled edge-list embeddings.')
    return counts


if __name__ == '__main__':
    check()
