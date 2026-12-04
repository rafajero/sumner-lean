"""Rebuild the proofs and reproduce the census and the original labelled examples."""
import argparse
import csv
import itertools
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
rounds = here.parent
imports = re.compile(r'^import (Sumner_\w+)$', re.MULTILINE)
audit = here / 'Sumner_Audit33.lean'
replay = here / 'Sumner_Replay33.lean'
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def has_heart(arcs, marked):
    # The absence of edges between the two outer parts means that each
    # connected component outside the marked set belongs to a single part.
    adj = [set() for _ in range(10)]
    indeg = [0] * 10
    outdeg = [0] * 10
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
        indeg[v] += 1
        outdeg[u] += 1

    def component(u, allowed):
        seen = {u}
        todo = [u]
        while todo:
            for v in adj[todo.pop()] & allowed - seen:
                seen.add(v)
                todo.append(v)
        return seen

    if component(next(iter(marked)), marked) != marked:
        return False
    rest = set(range(10)) - marked
    while rest:
        part = component(next(iter(rest)), rest)
        if not (all(indeg[v] == 1 for v in part) or all(outdeg[v] == 1 for v in part)):
            return False
        rest -= part
    return True


def check_examples(env):
    with (rounds / '32' / 'remaining.csv').open() as f:
        rows = list(csv.DictReader(f))
    [seven] = [r for r in rows if (r['n'], r['nonleaves']) == ('7', '3')]
    four = [r for r in rows if (r['n'], r['reid_wormald_test']) == ('10', '0')]
    assert len(four) == 4
    program = ['import Sumner_SubdividedLabels', 'import Sumner_FourCaterpillars',
               'open SumnerLocal.ThreeArmBounds']
    small_hearts = []
    for k, row in enumerate([*four, seven]):
        arcs = [tuple(map(int, arc.split('>'))) for arc in row['arcs'].split()]
        lean_list = '[' + ','.join(f'({u},{v})' for u, v in arcs) + ']'
        if k == 4:
            program.append(f'example : ∀ u v : Fin 7, SubdividedStar.Seven u v ↔ '
                           f'(u,v) ∈ ({lean_list} : List (Fin 7 × Fin 7)) := by decide')
        else:
            program.append(f'example : FourCaterpillars.edgeList {k} = '
                           f'({lean_list} : List (Fin 10 × Fin 10)) := by decide')
            internals = {v for v in range(10) if sum(v in arc for arc in arcs) > 1}
            assert len(internals) == 4 and has_heart(arcs, internals)
            triples = [h for h in itertools.combinations(range(10), 3) if has_heart(arcs, set(h))]
            small_hearts.append(triples)
    assert [((0, 1, 5) in h) for h in small_hearts] == [False, True, True, False]
    assert [bool(h) for h in small_hearts] == [False, True, True, False]
    subprocess.run(['lean', '-DwarningAsError=true', '--stdin'], env=env, check=True,
                   input='\n'.join(program) + '\n', text=True)
    print('Lean matched all five labelled examples against the prior CSV.', flush=True)
    print('Connected four-vertex hearts: all four. Three-vertex hearts: rows 2 and 3.', flush=True)


def run(rebuild_earlier):
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    print(version, flush=True)
    if 'version 4.8.0,' not in version:
        raise RuntimeError('The pinned project toolchain is Lean 4.8.0')
    sources = {p.stem: p for p in sorted(rounds.glob('[0-9][0-9]/Sumner_*.lean'))
               if int(p.parent.name) <= 33}
    expected = set(re.findall(r'^#print axioms (\S+)', audit.read_text(), re.MULTILINE))
    with tempfile.TemporaryDirectory() as build:
        env = dict(os.environ)
        env['LEAN_PATH'] = build + os.pathsep + env.get('LEAN_PATH', '')
        ready = set()
        rebuilt = []

        def compile_module(name):
            if name in ready:
                return
            source = sources[name]
            if int(source.parent.name) < 29 and not rebuild_earlier:
                cached = subprocess.run(['lean', '--stdin'], input=f'import {name}\n',
                                        env=env, text=True, capture_output=True)
                if cached.returncode == 0:
                    ready.add(name)
                    return
            for other in imports.findall(source.read_text()):
                compile_module(other)
            subprocess.run(['lean', '-DwarningAsError=true', f'--root={source.parent}',
                            '-o', str(Path(build) / f'{name}.olean'), str(source)],
                           env=env, check=True)
            rebuilt.append(name)
            ready.add(name)

        for root in imports.findall(audit.read_text()):
            compile_module(root)
        print(f'Rebuilt {len(rebuilt)} project modules.', flush=True)
        log = subprocess.check_output(['lean', '-DwarningAsError=true', str(audit)], env=env, text=True)
        print(log, end='', flush=True)
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
        reports += [(name, '') for name in re.findall(r"'([^']+)' does not depend on any axioms", log)]
        if len(reports) != len(expected) or {name for name, _ in reports} != expected:
            raise RuntimeError('Incomplete axiom report')
        for name, deps in reports:
            extra = {x.strip() for x in deps.split(',') if x.strip()} - allowed
            if extra:
                raise RuntimeError((name, extra))
        print(f'Axiom audit passed for {len(expected)} declarations.', flush=True)
        subprocess.run(['lean', '-DwarningAsError=true', '--run', str(replay)], env=env, check=True)
        check_examples(env)
    subprocess.run([sys.executable, str(here / 'census_deep.py'), '--check'], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--all-project', action='store_true', help='also rebuild pre-29 project dependencies')
    run(parser.parse_args().all_project)
