import Lean.Replay
import Lean

/-! Replay the new module in the environment of its four mathlib imports. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib.Algebra.Order.BigOperators.Group.Finset},
    {module := `Mathlib.Algebra.BigOperators.Ring},
    {module := `Mathlib.Data.Fintype.Card},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_MixedBrooms}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [`SumnerLocal.MixedBrooms.low_bound,
    `SumnerLocal.MixedBrooms.score,
    `SumnerLocal.MixedBrooms.marked_six,
    `SumnerLocal.MixedBrooms.sumner_mixed_brooms,
    `SumnerLocal.MixedBrooms.sumner_mixed_brooms_incoming] do
    unless fresh.contains target do throw (IO.userError s!"missing target {target}")
  for (_, info) in fresh.toList do
    if info.isUnsafe || info.isPartial then throw (IO.userError s!"unexpected unsafe or partial declaration {info.name}")
  let checked ← base.replay fresh
  for (name, info) in fresh.toList do
    if !info.isUnsafe && !info.isPartial && (checked.find? name).isNone then
      throw (IO.userError s!"declaration missing after replay: {name}")
  IO.println s!"Kernel replay succeeded ({fresh.toList.length} declarations in the module)."
