"""Use the previous round's literal injective search to test both prescribed tips."""
from pathlib import Path
from random import Random
from itertools import product
from runpy import run_path

previous = run_path(str(Path(__file__).absolute().parent.parent / '28' / 'check_embeddings.py'))
host, arm, search = (previous[k] for k in ('host', 'arm', 'search'))
join, verify = previous['combine'], previous['verify']
rng = Random(230046)


def check():
    count = 0
    for mode, pre, leaf, direction in product(range(6), range(2), range(2), range(2)):
        rows = host(46, mode)
        parts = (arm(False, pre, 1-pre), arm(bool(leaf)))
        marks = rng.sample(range(46), 16)
        rest = [x for x in range(46) if x not in marks]
        blocks = [marks[:8]+rest[:15], marks[8:]+rest[15:]]
        ready = []
        for block in blocks:
            pool = sum(1 << x for x in block)
            options = sorted(block[:8], key=lambda x:(rows[x] & pool).bit_count())
            for t in options:
                copies = [search(rows, edges, pool, (tip, t)) for edges, tip in parts]
                if all(copies):
                    ready.append((t,copies))
                    break
            else:
                raise AssertionError('no shared marked root in block')
        (x, first), (y, second) = ready
        if ((rows[x] >> y) & 1) == direction:
            left, right = first[0], second[1]
        else:
            left, right = second[0], first[1]
        edge = (0,1) if direction else (1,0)
        verify(rows, join(parts,[edge]), left+right)
        assert left[parts[0][1]] in marks and right[parts[1][1]] in marks
        count += 1
    print(f'{count} explicit 12+11 embeddings checked with BOTH tips in the specified 16 of 46 vertices.')


if __name__=='__main__':
    check()
