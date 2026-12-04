"""Recheck a numbered round with the pinned Lean installation and project sources."""
import argparse
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

imports = re.compile(r'^import (Sumner_\w+)$', re.MULTILINE)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}


def run(here, cached):
    here = here.resolve()
    number = int(here.name)
    rounds = here.parent
    audit = here / f'Sumner_Audit{number}.lean'
    replay = here / f'Sumner_Replay{number}.lean'
    version = subprocess.check_output(['lean', '--version'], text=True).strip()
    print(version, flush=True)
    if 'version 4.8.0,' not in version:
        raise RuntimeError('The pinned project toolchain is Lean 4.8.0')
    sources = {p.stem: p for p in sorted(rounds.glob('[0-9][0-9]/Sumner_*.lean'))
               if int(p.parent.name) <= number}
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
            if int(source.parent.name) < number and cached:
                cache_probe = subprocess.run(['lean', '--stdin'], input=f'import {name}\n',
                                        env=env, text=True, capture_output=True)
                if cache_probe.returncode == 0:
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
    if (here / 'classify_pivots.py').exists():
        subprocess.run([sys.executable, str(here / 'classify_pivots.py'), '--check'], check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('round', type=Path, help='directory of the round to verify')
    parser.add_argument('--cached', action='store_true', help='use importable earlier project modules')
    args = parser.parse_args()
    run(args.round, args.cached)
