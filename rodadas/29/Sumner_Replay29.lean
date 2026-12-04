import Lean.Replay
import Lean

/-! Recheck all new declarations and their project dependencies against mathlib. -/
open Lean

private def compilerAux : Name → Bool
  | .str _ tail => tail == "_cstage1" || tail == "_cstage2" || tail == "_unsafe_rec" ||
      tail.startsWith "_spec_" || tail.startsWith "_elambda_"
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Data.Fintype.Sum},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_ThreeArmCertificate}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.Bridge.Blocks.both_from_joint,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.reserve_window,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.common_high,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.common_low,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.short_joint,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.short_pair_joint,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.thirtythree_in_fiftytwo,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.thirtythree_in_fiftyseven,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.longer_extra,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_joint,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_both,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_fixed,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.fixed_with_27,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.mixed_pair_order,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Paired.thirtyfour_in_fiftyseven,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median.rotate_head,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Median.best_middle,
    `SumnerLocal.ThreeArmBounds.Tree.lift_stats,
    `SumnerLocal.ThreeArmBounds.Tree.arm_stats,
    `SumnerLocal.ThreeArmBounds.Tree.family_stats,
    `SumnerLocal.ThreeArmBounds.Tree.length_uniform_cutoff,
    `SumnerLocal.ThreeArmBounds.Tree.order,
    `SumnerLocal.ThreeArmBounds.Greedy.first_free,
    `SumnerLocal.ThreeArmBounds.Greedy.advance,
    `SumnerLocal.ThreeArmBounds.Greedy.schedule,
    `SumnerLocal.ThreeArmBounds.Greedy.cut,
    `SumnerLocal.ThreeArmBounds.Greedy.prefix_bound,
    `SumnerLocal.ThreeArmBounds.Greedy.fits,
    `SumnerLocal.ThreeArmBounds.Greedy.ordered_host,
    `SumnerLocal.ThreeArmBounds.Plan.embed,
    `SumnerLocal.ThreeArmBounds.Plan.graft_tips,
    `SumnerLocal.ThreeArmBounds.Figure.path_stats,
    `SumnerLocal.ThreeArmBounds.Figure.first_stats,
    `SumnerLocal.ThreeArmBounds.Figure.arm_stats,
    `SumnerLocal.ThreeArmBounds.Figure.family_stats,
    `SumnerLocal.ThreeArmBounds.Figure.all_three,
    `SumnerLocal.ThreeArmBounds.View.family,
    `SumnerLocal.ThreeArmBounds.six_lengths,
    `SumnerLocal.ThreeArmBounds.n_add_twentyfour,
    `SumnerLocal.ThreeArmBounds.labelled_bound,
    `SumnerLocal.ThreeArmBounds.short_in_fifty,
    `SumnerLocal.ThreeArmBounds.one_in_fiftyone] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  let mut checkedDecls : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh.toList do
    if let .axiomInfo _ := info then throw (IO.userError s!"unexpected project axiom {name}")
    if info.isUnsafe || info.isPartial then
      unless compilerAux name do throw (IO.userError s!"unexpected unsafe declaration {name}")
      runtime := runtime.insert name
    else
      checkedDecls := checkedDecls.insert name info
  for (name, info) in checkedDecls.toList do
    for dep in info.getUsedConstantsAsSet do
      if runtime.contains dep then throw (IO.userError s!"{name} refers to a compiler helper {dep}")
  let checked ← base.replay checkedDecls
  for (name, _) in checkedDecls.toList do
    unless (checked.find? name).isSome do throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations across rounds 9 and 13–29."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
