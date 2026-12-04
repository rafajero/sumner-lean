import Lean.Replay
import Lean

/-! Recheck all new declarations and their project dependencies against mathlib. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Data.Fintype.Sum},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_TwoLengths}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.fits_iff,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.upstream,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.stretch_first,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.stretch_last,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.stretch_inside,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.step_cases,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.ten_slots,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.along,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.lift_walk,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.high,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.anchor_long,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.anchor,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.spanning_skeleton,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.marked_arm,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.necessary_marks,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.exact_candidates,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.tree_order,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.mixed_sizes,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.whole_tree,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed.SecondSite.Interior.Long.twentythree_in_thirtyone] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if let .axiomInfo _ := info then throw (IO.userError s!"unexpected project axiom {info.name}")
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25 and 26)."
