import Lean.Replay
import Lean.Compiler.Old
import Lean

open Lean

private def compilerAux : Name → Bool
  | .str _ tail => tail == "_cstage1" || tail == "_cstage2" || tail == "_unsafe_rec" ||
      tail.startsWith "_spec_" || tail.startsWith "_elambda_"
  | _ => false

private def compilerLambda (env : Environment) (name : Name) : Bool :=
  match name with
  | .str parent last =>
    match (last.drop "_elambda_".length).toNat?, env.find? parent with
    | some n, some (.defnInfo _) => Compiler.mkEagerLambdaLiftingName parent n == name
    | _, _ => false
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Sumner_PathSlide}, {module := `Mathlib.Logic.Relation}, {module := `Mathlib.Order.Bounds.Basic}, {module := `Mathlib.Logic.Equiv.Set}] {}
  let built ← importModules #[{module := `Sumner_CycleChoices}] {}
  let fresh := built.constants.toList.filter (fun (name, _) => (base.find? name).isNone)
  let mut declarations : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh do
    if let .axiomInfo _ := info then
      unless info.isUnsafe && compilerLambda built name do
        throw (IO.userError s!"unexpected axiom {name}")
      runtime := runtime.insert name
    else if info.isUnsafe || info.isPartial then
      unless compilerAux name do throw (IO.userError s!"unexpected unsafe declaration {name}")
      runtime := runtime.insert name
    else
      declarations := declarations.insert name info
  for (name, info) in declarations.toList do
    for dep in info.getUsedConstantsAsSet do
      if runtime.contains dep then
        throw (IO.userError s!"{name} refers to compiler auxiliary {dep}")
  let checked ← base.replay declarations
  for (name, _) in declarations.toList do
    unless (checked.find? name).isSome do throw (IO.userError s!"declaration missing: {name}")
  for target in [
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.legal_iff_closed,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.least_closed,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.least_legal,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.unavoidable_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.alone_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.endpoints,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.padded_range,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.turn_spec,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.part_eq_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.shared_part,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.open_ends,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.placed,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.same_range,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.fixed_parent,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.same_board,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.minimal_repair,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.vertexwise_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.repair_iff] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-75 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
