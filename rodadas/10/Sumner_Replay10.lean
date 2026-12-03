import Lean.Replay
import Lean

/-! Replay both research modules starting from the four mathlib imports. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_ThreeChoices}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.ThreeChoices.marked_triples,
    `SumnerLocal.MixedBrooms.ThreeChoices.four_endpoints,
    `SumnerLocal.MixedBrooms.ThreeChoices.two_choices_fail,
    `SumnerLocal.MixedBrooms.ThreeChoices.from_degrees,
    `SumnerLocal.MixedBrooms.ThreeChoices.mixed_broom_bound,
    `SumnerLocal.MixedBrooms.ThreeChoices.mixed_broom_incoming_bound] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9 and 10)."
