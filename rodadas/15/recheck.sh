#!/usr/bin/env bash
# Run from rodadas/09 with lake env bash ../15/recheck.sh.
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
python3 "$here/generate_covers.py" "$out"
build "$here" Sumner_MarkedCover
for module in Sumner_SevenIn Sumner_SevenOut Sumner_EightIn Sumner_EightOut Sumner_NineOut; do
    cmp "$out/$module.lean" "$here/$module.lean"
    build "$here" "$module"
done
build "$here" Sumner_MarkedFrontier
lean -DwarningAsError=true "$here/Sumner_Audit15.lean" > "$out/axioms.log"
cat "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
if len(reports) != 11 or len({name for name, _ in reports}) != 11:
    raise SystemExit('missing axiom report')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
for name, deps in reports:
    unexpected = {x.strip() for x in deps.split(',')} - allowed
    if unexpected:
        raise SystemExit(f'{name} has unexpected dependencies {unexpected}')
print('Axiom audit passed for all 11 targets.')
PY
lean -DwarningAsError=true --run "$here/Sumner_Replay15.lean"
c++ -std=c++17 -O2 -Wall -Wextra "$sibling/14/check_marks.cpp" -o "$out/check_marks"
"$out/check_marks"
c++ -std=c++17 -O2 -Wall -Wextra "$here/check_nine.cpp" -o "$out/check_nine"
"$out/check_nine"
