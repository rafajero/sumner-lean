import Lean.Replay
import Lean

/-! Replay the round 9 and round 11 dependencies and both new research modules starting from the four mathlib imports. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_OneInwardSharp}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.OneInward.marked_pair,
    `SumnerLocal.MixedBrooms.OneInward.all_but_one,
    `SumnerLocal.MixedBrooms.OneInward.from_degrees,
    `SumnerLocal.MixedBrooms.OneInward.host_bound,
    `SumnerLocal.MixedBrooms.OneInward.incoming_bound,
    `SumnerLocal.MixedBrooms.OneInward.ten_in_eleven,
    `SumnerLocal.MixedBrooms.OneInward.Sharp.host_order,
    `SumnerLocal.MixedBrooms.OneInward.Sharp.joined_tournament,
    `SumnerLocal.MixedBrooms.OneInward.Sharp.three_bad,
    `SumnerLocal.MixedBrooms.OneInward.Sharp.zero_obstruction,
    `SumnerLocal.MixedBrooms.OneInward.Sharp.exact_threshold,
    `SumnerLocal.MixedBrooms.OneInward.Sharp.one_each_threshold] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9, 11 and 12)."
