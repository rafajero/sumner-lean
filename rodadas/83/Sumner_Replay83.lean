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
  let base ← importModules #[{module := `Sumner_MoveMinimum}, {module := `Sumner_PortSmall},
    {module := `Sumner_PortGrowth}, {module := `Sumner_DoubleProfile}] {}
  let built ← importModules #[{module := `Sumner_Profile83}, {module := `Sumner_TwoWitness}, {module := `Sumner_Reserve},
    {module := `Sumner_MoveMinimum}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoVacancies.free_after,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoVacancies.gain_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoWitness.endpoints,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoWitness.fixed_rows,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoWitness.options,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoWitness.seven_and_escape,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.TwoWitness.gain_eight,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Reserve83.covers,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Reserve83.extend,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Reserve83.every_pruned_copy,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.original26,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.first36,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.shortest,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.metrics,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.minimum0,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.minimum1,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.minimum2,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.cutoff,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.counts,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.oriented,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.connected,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.acyclic,
    `SumnerLocal.ThreeArmBounds.Pivot.Family83.no_heart_four] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-83 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
