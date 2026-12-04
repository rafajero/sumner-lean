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
  let built ← importModules #[{module := `Sumner_SubdividedLabels}, {module := `Sumner_CensusMargin}, {module := `Sumner_FourCaterpillars}] {}
  let mut fresh : HashMap Name ConstantInfo := {}
  for (name, info) in built.constants.toList do
    if (base.find? name).isNone then
      fresh := fresh.insert name info
  for target in [
    `SumnerLocal.ThreeArmBounds.SubdividedStar.from_pools,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.swap,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.two_saved,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.order,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.labelled,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.at_two_less,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.uniform_exact,
    `SumnerLocal.ThreeArmBounds.SubdividedStar.seven_in_ten,
    `SumnerLocal.ThreeArmBounds.SinkExtension.order,
    `SumnerLocal.ThreeArmBounds.SinkExtension.at_sink,
    `SumnerLocal.ThreeArmBounds.SinkExtension.universal,
    `SumnerLocal.ThreeArmBounds.SinkExtension.arborescence,
    `SumnerLocal.ThreeArmBounds.SignedTree.Order.with_savings,
    `SumnerLocal.ThreeArmBounds.FourCaterpillars.inward_in_eight,
    `SumnerLocal.ThreeArmBounds.FourCaterpillars.outward_in_nine,
    `SumnerLocal.ThreeArmBounds.FourCaterpillars.pattern_eighteen,
    `SumnerLocal.ThreeArmBounds.FourCaterpillars.all_four] do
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
  IO.println s!"Kernel replay succeeded for {checkedDecls.toList.length} declarations in the round-33 dependency closure."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
