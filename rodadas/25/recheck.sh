#!/usr/bin/env bash
# Run from rodadas/09 with lake env bash ../25/recheck.sh.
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
import Sumner_TailFamily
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
    for module in Sumner_SevenSkeleton Sumner_SecondBranch Sumner_TwoSiteFamily; do
        build "$sibling/23" "$module"
    done
    for module in Sumner_MedianWindow Sumner_AnchoredSeven Sumner_TailScaffold Sumner_DirectedGrowth Sumner_OptimalTail Sumner_TailFamily; do
        build "$sibling/24" "$module"
    done
fi
for module in Sumner_IntervalMoves Sumner_WindowGrowth Sumner_WindowPrefix Sumner_WindowBounds Sumner_InteriorHigh Sumner_InteriorEight Sumner_InteriorNine Sumner_InteriorFamilies Sumner_ForkObstruction; do
    build "$here" "$module"
done
lean -DwarningAsError=true "$here/Sumner_Audit25.lean" > "$out/axioms.log"
cat "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
reports.extend((name, '') for name in re.findall(r"'([^']+)' does not depend on any axioms", text))
expected = {
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.stable_of_best',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.localEight',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.localNine',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.pack',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.median_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.upper',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.extend_prefix',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.rank',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.lower',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.exact_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.order',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.one_out',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.high_slots',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.lastEight',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.lastNine',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.anchorEight',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.anchorNine',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.highEight',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.highNine',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.upstreamEight',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.upstreamNine',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.exactEight',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.exactNine',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.familyEight',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.familyNine',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.triangleTail_law',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.no_spanning_fork'
}
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    raise SystemExit('missing axiom report')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
for name, deps in reports:
    unexpected = {x.strip() for x in deps.split(',') if x.strip()} - allowed
    if unexpected:
        raise SystemExit(f'{name} has unexpected dependencies {unexpected}')
print('Axiom audit passed for all 27 targets.')
PY
lean -DwarningAsError=true --run "$here/Sumner_Replay25.lean"
c++ -std=c++17 -O2 -Wall -Wextra -Werror "$here/check_windows.cpp" -o "$out/check_windows"
"$out/check_windows"
