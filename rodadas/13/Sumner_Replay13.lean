import Lean.Replay
import Lean

/-! Replay the round 9 and round 11 dependencies and the three new modules from the five mathlib imports. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Data.Fintype.Option},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_LeafOrientations}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.MixedBrooms.MixedCentre.distinct_roles,
    `SumnerLocal.MixedBrooms.MixedCentre.marked_pair,
    `SumnerLocal.MixedBrooms.MixedCentre.all_but_one,
    `SumnerLocal.MixedBrooms.MixedCentre.from_degrees,
    `SumnerLocal.MixedBrooms.MixedCentre.host_bound,
    `SumnerLocal.MixedBrooms.MixedCentre.incoming_bound,
    `SumnerLocal.MixedBrooms.MixedCentre.eleven_in_thirteen,
    `SumnerLocal.MixedBrooms.MixedCentre.five_from_degrees,
    `SumnerLocal.MixedBrooms.MixedCentre.five_sumner_bound,
    `SumnerLocal.MixedBrooms.MixedCentre.twelve_in_fifteen,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.host_order,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.joined_tournament,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.twins_fail,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.exact_threshold,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.two_in_one_out,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.no_inward_iff,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.outward_only,
    `SumnerLocal.MixedBrooms.MixedCentre.Sharp.all_orientations] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations across rounds 9, 11 and 13)."
