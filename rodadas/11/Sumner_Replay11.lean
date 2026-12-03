import Lean.Replay
import Lean

/-! Replay the round 9 dependency and the three new research modules starting from the four mathlib imports. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_ReversedSmall}, {module := `Sumner_ReversedSharp}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.ReversedSpine.marked_pair,
    `SumnerLocal.MixedBrooms.ReversedSpine.all_but_one,
    `SumnerLocal.MixedBrooms.ReversedSpine.from_degrees,
    `SumnerLocal.MixedBrooms.ReversedSpine.host_bound,
    `SumnerLocal.MixedBrooms.ReversedSpine.incoming_bound,
    `SumnerLocal.MixedBrooms.ReversedSpine.ten_in_twelve,
    `SumnerLocal.MixedBrooms.ReversedSpine.four_allowed,
    `SumnerLocal.MixedBrooms.ReversedSpine.at_most_three_bad,
    `SumnerLocal.MixedBrooms.ReversedSpine.source_obstruction,
    `SumnerLocal.MixedBrooms.ReversedSpine.Sharp.host_order,
    `SumnerLocal.MixedBrooms.ReversedSpine.Sharp.joined_tournament,
    `SumnerLocal.MixedBrooms.ReversedSpine.Sharp.upper_triangle_fails] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9 and 11)."
