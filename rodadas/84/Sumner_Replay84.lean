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
  let base ← importModules #[{module := `Sumner_Family83}, {module := `Mathlib.Tactic.FinCases},
    {module := `Sumner_PureLeafTransfer}, {module := `Sumner_LeafAtSecondPivot}] {}
  let built ← importModules #[{module := `Sumner_Independent84}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.right0_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.right1_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.right3_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.labelledOne32,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.left1_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.left3_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.window_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.diagonal_tail,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.labelled_all,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.sumner_family,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.restrict_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.two_unmatched,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.at_zero,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.incoming_side,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned.leftPiece_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned.before_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned.after_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned.outgoing_side,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned.independent_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.Round84.Pruned.nodes_order] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-84 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
