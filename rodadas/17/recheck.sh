#!/usr/bin/env bash
# Run from rodadas/09 with lake env bash ../17/recheck.sh.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
sibling=$(dirname "$here")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
build() {
    lean -DwarningAsError=true --root="$1" -o "$out/$2.olean" "$1/$2.lean"
}
lean --version
build "$sibling/09" Sumner_MixedBrooms
build "$sibling/13" Sumner_MixedCentre
for module in Sumner_Attachment Sumner_AttachmentSharp Sumner_AttachmentExamples; do
    build "$sibling/14" "$module"
done
for module in Sumner_MarkedCover Sumner_EightIn Sumner_NineOut; do
    build "$sibling/15" "$module"
done
for module in Sumner_PathFan Sumner_FanSharp Sumner_Graft Sumner_LabelledGraft; do
    build "$sibling/16" "$module"
done
for module in Sumner_Turn Sumner_TurnSharp Sumner_TurnLabels Sumner_TurnFamily Sumner_InteriorTurn; do
    build "$here" "$module"
done
lean -DwarningAsError=true "$here/Sumner_Audit17.lean" > "$out/axioms.log"
cat "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
if len(reports) != 20 or len({name for name, _ in reports}) != 20:
    raise SystemExit('missing axiom report')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
for name, deps in reports:
    unexpected = {x.strip() for x in deps.split(',')} - allowed
    if unexpected:
        raise SystemExit(f'{name} has unexpected dependencies {unexpected}')
print('Axiom audit passed for all 20 targets.')
PY
lean -DwarningAsError=true --run "$here/Sumner_Replay17.lean"
c++ -std=c++17 -O2 -Wall -Wextra -Werror "$here/check_turn.cpp" -o "$out/check_turn"
"$out/check_turn"
