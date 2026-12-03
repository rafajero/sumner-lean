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
  let built ← importModules #[{module := `Sumner_InteriorTurn}, {module := `Sumner_TurnSharp}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.Attachment.Turn.two_marks,
    `SumnerLocal.MixedBrooms.Attachment.Turn.reset,
    `SumnerLocal.MixedBrooms.Attachment.Turn.iterate,
    `SumnerLocal.MixedBrooms.Attachment.Turn.fork_pairs,
    `SumnerLocal.MixedBrooms.Attachment.Turn.exact_connector_order,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.shape_count,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.realize_turns,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.labelled_pairs,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.labelled_fork,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.labelled_reset,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.stem_count,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.rooted_stem,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.hub,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.vertex_count,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.family_bound,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.sumner_family,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.nineteen_in_twenty_one,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.interior_count,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.interior_bound,
    `SumnerLocal.MixedBrooms.Attachment.Turn.Labels.interior_sumner] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if let .axiomInfo _ := info then throw (IO.userError s!"unexpected project axiom {info.name}")
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9, 13, 14, 15, 16 and 17)."
