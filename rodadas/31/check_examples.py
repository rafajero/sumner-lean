"""Compare the concrete trees with the previous round's exhaustive root test."""
import re
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / '30'))
from classify import classify


def double_star(a, b):
    return ((0, 1),) + tuple((0, i) for i in range(2, a + 2)) + tuple(
        (i, 1) for i in range(a + 2, a + b + 2))


def check():
    for a, b in [(2, 3), (3, 2)]:
        group, _ = classify(7, double_star(a, b))
        assert group == 'outside'
    print('Both seven-vertex orientations miss the separate-component budget at every admissible root.')
    source = (here / 'Sumner_ForkExample.lean').read_text()
    literal = re.search(r'def arcs\s*:\s*List \(Fin 13 × Fin 13\)\s*:=\s*\[([^\]]+)\]', source)
    assert literal
    edges = tuple((int(x), int(y)) for x, y in re.findall(r'\((\d+),\s*(\d+)\)', literal.group(1)))
    assert len(set(edges)) == 12
    group, rows = classify(13, edges)
    assert group == 'more'
    assert len(rows) == 10
    assert min(extra for _, _, extra, _ in rows) == 2
    passing = [(root, dual, extra, support) for root, dual, extra, support in rows
               if 2 * extra + 1 <= support]
    assert passing == [(0, False, 2, 5)]
    print('Thirteen-vertex witness: 26 root/orientation choices, 10 source roots,')
    print('0 accepted by paths or one fork, 1 by the general criterion.')
    print('root  dual  extra  forward parents')
    for root, dual, extra, support in rows:
        print(f'{root:4}  {int(dual):4}  {extra:5}  {support:15}')


if __name__ == '__main__':
    check()
