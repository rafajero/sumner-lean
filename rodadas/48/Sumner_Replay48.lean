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
    {module := `Mathlib.Data.Fintype.Option},
    {module := `Mathlib.Tactic.Linarith}] {}
  let built ← importModules #[{module := `Sumner_LeafResults}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.ThreeArmBounds.LeafStep.with_reserve,
    `SumnerLocal.ThreeArmBounds.LeafStep.labelled,
    `SumnerLocal.ThreeArmBounds.LeafStep.free_neighbor,
    `SumnerLocal.ThreeArmBounds.LeafStep.repeat_at_sink,
    `SumnerLocal.ThreeArmBounds.LeafStep.Iterated.any_number,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafTrials.original_in_30,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafTrials.extensions16,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafTrials.extensions17,
    `SumnerLocal.ThreeArmBounds.LeafStep.same_seed,
    `SumnerLocal.ThreeArmBounds.LeafStep.next_labels,
    `SumnerLocal.ThreeArmBounds.LeafStep.next_edges,
    `SumnerLocal.ThreeArmBounds.LeafStep.neighbor_at_17,
    `SumnerLocal.ThreeArmBounds.LeafStep.neighbor_at_18] do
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
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations in the round-48 dependency closure."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
