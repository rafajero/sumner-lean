#!/usr/bin/env bash
# Run from rodadas/09 with lake env bash ../29/recheck.sh.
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
import Sumner_ThreeArms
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
    for module in Sumner_RootDegrees Sumner_OutLeaf Sumner_OutLeafBounds Sumner_RootBridge Sumner_JoinedArms; do
        build "$sibling/27" "$module"
    done
    for module in Sumner_MarkedBlocks Sumner_FixedPair Sumner_ThreeArms; do
        build "$sibling/28" "$module"
    done
fi
for module in Sumner_JointTip Sumner_DownForest Sumner_MixedLengths Sumner_GreedyPositions Sumner_GreedyCount Sumner_MedianPositions Sumner_OrderedTrees Sumner_Packets Sumner_AllThreeLengths Sumner_ThreeArmCertificate; do
    build "$here" "$module"
done
lean -DwarningAsError=true "$here/Sumner_Audit29.lean" > "$out/axioms.log"
cat "$out/axioms.log"
python3 - "$out/axioms.log" <<'PY'
import re, sys
from pathlib import Path
text = Path(sys.argv[1]).read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
reports.extend((name, '') for name in re.findall(r"'([^']+)' does not depend on any axioms", text))
expected = {
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks.both_from_joint',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.reserve_window',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.common_high',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.common_low',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.short_joint',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.short_pair_joint',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.thirtythree_in_fiftytwo',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.thirtythree_in_fiftyseven',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.longer_extra',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_joint',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_both',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_fixed',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.fixed_with_27',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_pair_order',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.thirtyfour_in_fiftyseven',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median.rotate_head',
    'SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median.best_middle',
    'SumnerLocal.ThreeArmBounds.Tree.lift_stats',
    'SumnerLocal.ThreeArmBounds.Tree.arm_stats',
    'SumnerLocal.ThreeArmBounds.Tree.family_stats',
    'SumnerLocal.ThreeArmBounds.Tree.length_uniform_cutoff',
    'SumnerLocal.ThreeArmBounds.Tree.order',
    'SumnerLocal.ThreeArmBounds.Greedy.first_free',
    'SumnerLocal.ThreeArmBounds.Greedy.advance',
    'SumnerLocal.ThreeArmBounds.Greedy.schedule',
    'SumnerLocal.ThreeArmBounds.Greedy.cut',
    'SumnerLocal.ThreeArmBounds.Greedy.prefix_bound',
    'SumnerLocal.ThreeArmBounds.Greedy.fits',
    'SumnerLocal.ThreeArmBounds.Greedy.ordered_host',
    'SumnerLocal.ThreeArmBounds.Plan.embed',
    'SumnerLocal.ThreeArmBounds.Plan.graft_tips',
    'SumnerLocal.ThreeArmBounds.Figure.path_stats',
    'SumnerLocal.ThreeArmBounds.Figure.first_stats',
    'SumnerLocal.ThreeArmBounds.Figure.arm_stats',
    'SumnerLocal.ThreeArmBounds.Figure.family_stats',
    'SumnerLocal.ThreeArmBounds.Figure.all_three',
    'SumnerLocal.ThreeArmBounds.View.family',
    'SumnerLocal.ThreeArmBounds.six_lengths',
    'SumnerLocal.ThreeArmBounds.n_add_twentyfour',
    'SumnerLocal.ThreeArmBounds.labelled_bound',
    'SumnerLocal.ThreeArmBounds.short_in_fifty',
    'SumnerLocal.ThreeArmBounds.one_in_fiftyone'
}
if len(reports) != len(expected) or {name for name, _ in reports} != expected:
    raise SystemExit('missing axiom report')
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
for name, deps in reports:
    unexpected = {x.strip() for x in deps.split(',') if x.strip()} - allowed
    if unexpected:
        raise SystemExit(f'{name} has unexpected dependencies {unexpected}')
print('Axiom audit passed for all 42 targets.')
PY
lean -DwarningAsError=true --run "$here/Sumner_Replay29.lean"
python3 "$here/check_embeddings.py"
python3 "$here/check_marks.py"
