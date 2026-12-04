#!/usr/bin/env bash
# Run from rodadas/09 with lake env bash ../27/recheck.sh.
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
import Sumner_TwoLengths
import Sumner_ForkObstruction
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
    for module in Sumner_IntervalMoves Sumner_WindowGrowth Sumner_WindowPrefix Sumner_WindowBounds Sumner_InteriorHigh Sumner_InteriorEight Sumner_InteriorNine Sumner_InteriorFamilies Sumner_ForkObstruction; do
        build "$sibling/25" "$module"
    done
    for module in Sumner_LongWindow Sumner_Stretch Sumner_CoupledEnds Sumner_LiftWindow Sumner_LongHigh Sumner_AllLengths Sumner_TwoLengths; do
        build "$sibling/26" "$module"
    done
fi
for module in Sumner_RootDegrees Sumner_OutLeaf Sumner_OutLeafBounds Sumner_RootBridge Sumner_JoinedArms; do
    build "$here" "$module"
done
lean -DwarningAsError=true "$here/Sumner_Audit27.lean" > "$out/axioms.log"
cat "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
reports.extend((name, '') for name in re.findall(r"'([^']+)' does not depend on any axioms", text))
expected = {
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.RootDegrees.degree_total',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.one_flip',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.pack',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.forget',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.necessary',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.outside_six',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.counterexample16',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.high',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.fill_frame',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.rich_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.marked_arm',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.OutLeaf.exact_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.order',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.forget_mark',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.common_root',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.attach',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.marked_bridge',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.sumner_bridge',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.arm_order',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.arm_marks',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.with_remainder',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.order',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.marked_pair',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.two_arms',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.twentytwo_in_thirtyfour'
}
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    raise SystemExit('missing axiom report')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
for name, deps in reports:
    unexpected = {x.strip() for x in deps.split(',') if x.strip()} - allowed
    if unexpected:
        raise SystemExit(f'{name} has unexpected dependencies {unexpected}')
print('Axiom audit passed for all 25 targets.')
PY
lean -DwarningAsError=true --run "$here/Sumner_Replay27.lean"
c++ -std=c++17 -O2 -Wall -Wextra -Werror "$here/check_bridge.cpp" -o "$out/check_bridge"
"$out/check_bridge"
