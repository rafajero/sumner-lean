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
  let built ← importModules #[{module := `Sumner_UnequalLabels}, {module := `Sumner_ForkExample}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.ThreeArmBounds.DoubleStar.balanced,
    `SumnerLocal.ThreeArmBounds.DoubleStar.swap,
    `SumnerLocal.ThreeArmBounds.DoubleStar.sumner_bound,
    `SumnerLocal.ThreeArmBounds.DoubleStar.two_saved,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.order,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.labelled_iff,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.at_sumner,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.at_two_less,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.two_three_in_ten,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.necessary,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.one_side_exact,
    `SumnerLocal.ThreeArmBounds.DoubleStar.Unequal.uniform_exact,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.splitFiber,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.capacity_iff,
    `SumnerLocal.ThreeArmBounds.SignedTree.Padding.demand_le_extra,
    `SumnerLocal.ThreeArmBounds.SignedTree.root_demand,
    `SumnerLocal.ThreeArmBounds.SignedTree.assigned_slots,
    `SumnerLocal.ThreeArmBounds.SignedTree.fork_capacity,
    `SumnerLocal.ThreeArmBounds.SignedTree.fork_extra_count,
    `SumnerLocal.ThreeArmBounds.SignedTree.feasible_iff,
    `SumnerLocal.ThreeArmBounds.SignedTree.multiple_forks_sumner,
    `SumnerLocal.ThreeArmBounds.SignedTree.demand_at_one_component,
    `SumnerLocal.ThreeArmBounds.SignedTree.two_forks_in_one,
    `SumnerLocal.ThreeArmBounds.SignedTree.demand_by_degree,
    `SumnerLocal.ThreeArmBounds.Plan.terminal_excess,
    `SumnerLocal.ThreeArmBounds.Rooting.multiple_forks_on,
    `SumnerLocal.ThreeArmBounds.Rooting.demand_eq_input,
    `SumnerLocal.ThreeArmBounds.Rooting.supports_eq_input,
    `SumnerLocal.ThreeArmBounds.Rooting.at_sumner_by_degrees,
    `SumnerLocal.ThreeArmBounds.ForkExample.input_counts,
    `SumnerLocal.ThreeArmBounds.ForkExample.in_twenty_four] do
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
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations in the round-31 dependency closure."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
