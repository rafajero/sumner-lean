"""Run inside the repository's Lean 4.8 environment (rodadas/09)."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
rounds = here.parent
audit = here / "Sumner_Audit30.lean"
replay = here / "Sumner_Replay30.lean"
imports = re.compile(r"^import (Sumner_\w+)$", re.MULTILINE)
expected = set(re.findall(r"^#print axioms (\S+)", audit.read_text(), re.MULTILINE))
allowed = {"propext", "Classical.choice", "Quot.sound"}
sources = {p.stem: p for p in sorted(rounds.glob("[0-9][0-9]/Sumner_*.lean"))}


def run():
    subprocess.run(["lean", "--version"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ)
        env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")
        built = set()

        def compile_module(name):
            if name in built:
                return
            local = here / (name + ".lean")
            previous = sources.get(name)
            if not local.exists() and (previous is None or previous.parent.name != "29"):
                cached = subprocess.run(["lean", "--stdin"], input=f"import {name}\n",
                                        text=True, env=env, capture_output=True)
                if cached.returncode == 0:
                    built.add(name)
                    return
            source = local if local.exists() else sources[name]
            for dependency in imports.findall(source.read_text()):
                compile_module(dependency)
            subprocess.run(["lean", "-DwarningAsError=true", f"--root={source.parent}",
                            "-o", str(Path(tmp) / (name + ".olean")), str(source)],
                           env=env, check=True)
            built.add(name)

        for name in imports.findall(audit.read_text()):
            compile_module(name)
        log = subprocess.check_output(["lean", "-DwarningAsError=true", str(audit)],
                                      env=env, text=True)
        print(log, end="")
        reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
        reports += [(n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
        if len(reports) != len(expected) or {name for name, _ in reports} != expected:
            raise ValueError("Incomplete axiom report")
        for name, deps in reports:
            extra = {x.strip() for x in deps.split(",") if x.strip()} - allowed
            if extra:
                raise ValueError((name, extra))
        print(f"Axiom audit passed for {len(expected)} declarations.", flush=True)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", str(replay)], env=env, check=True)
    subprocess.run(["python3", str(here / "classify.py")], check=True)


if __name__ == "__main__":
    run()
