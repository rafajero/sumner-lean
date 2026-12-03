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
  let built ← importModules #[{module := `Sumner_LabelledGraft}, {module := `Sumner_FanSharp}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.Attachment.PathFan.path_fan,
    `SumnerLocal.MixedBrooms.Attachment.PathFan.fan_obstruction,
    `SumnerLocal.MixedBrooms.Attachment.PathFan.exact_fan_order,
    `SumnerLocal.MixedBrooms.Attachment.Graft.graft,
    `SumnerLocal.MixedBrooms.Attachment.Graft.fork_guarantee,
    `SumnerLocal.MixedBrooms.Attachment.Graft.family_bound,
    `SumnerLocal.MixedBrooms.Attachment.Graft.sumner_family,
    `SumnerLocal.MixedBrooms.Attachment.Graft.outward_saving,
    `SumnerLocal.MixedBrooms.Attachment.Graft.opposite_leaf_saving,
    `SumnerLocal.MixedBrooms.Attachment.Graft.Labelled.vertex_count,
    `SumnerLocal.MixedBrooms.Attachment.Graft.Labelled.realize,
    `SumnerLocal.MixedBrooms.Attachment.Graft.Labelled.embeds_sumner,
    `SumnerLocal.MixedBrooms.Attachment.Graft.Labelled.embeds_outward,
    `SumnerLocal.MixedBrooms.Attachment.Graft.Labelled.embeds_opposite_leaf,
    `SumnerLocal.MixedBrooms.Attachment.Graft.Labelled.fifteen_in_twenty_three] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if let .axiomInfo _ := info then throw (IO.userError s!"unexpected project axiom {info.name}")
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9, 13, 14, 15 and 16)."
