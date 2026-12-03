#!/usr/bin/env bash
# Run from rodadas/09 with lake env bash ../23/recheck.sh.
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
# Reuse compiled imports when supplied by the project environment.
if ! lean --stdin >/dev/null 2>&1 <<'LEAN'
import Sumner_BendFirst
LEAN
then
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
        build "$sibling/17" "$module"
    done
    for module in Sumner_LeafSlots Sumner_LeafFamily Sumner_LeafSharp; do
        build "$sibling/18" "$module"
    done
    for module in Sumner_RunLabels Sumner_RunBound Sumner_RunSharp Sumner_RunFamily; do
        build "$sibling/19" "$module"
    done
    for module in Sumner_AdaptiveBend Sumner_AnySpine Sumner_SpineTrace; do
        build "$sibling/20" "$module"
    done
    for module in Sumner_MarkedScore Sumner_LeanRun Sumner_LeafyBend Sumner_LeafyExamples; do
        build "$sibling/21" "$module"
    done
    for module in Sumner_MixedScore Sumner_MixedBend Sumner_BendFirst; do
        build "$sibling/22" "$module"
    done
fi
for module in Sumner_SevenSkeleton Sumner_SecondBranch Sumner_TwoSiteFamily Sumner_TwentyLabels; do
    build "$here" "$module"
done
lean -DwarningAsError=true "$here/Sumner_Audit23.lean" > "$out/axioms.log"
cat "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
reports.extend((name, '') for name in re.findall(r"'([^']+)' does not depend on any axioms", text))
expected = {
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.path_on_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.ordered_seven',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.seven',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.marked_arm',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.min_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.exact_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.order',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.one_out',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.twenty_in_twentyfive',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.all_leaves',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.exact_labels',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.labelled_twenty'
}
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    raise SystemExit('missing axiom report')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
for name, deps in reports:
    unexpected = {x.strip() for x in deps.split(',') if x.strip()} - allowed
    if unexpected:
        raise SystemExit(f'{name} has unexpected dependencies {unexpected}')
print('Axiom audit passed for all 12 targets.')
PY
lean -DwarningAsError=true --run "$here/Sumner_Replay23.lean"
c++ -std=c++17 -O2 -Wall -Wextra -Werror "$here/check_branches.cpp" -o "$out/check_branches"
"$out/check_branches"
