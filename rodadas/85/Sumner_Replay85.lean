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
  let base ← importModules #[{module := `Sumner_Independent84}, {module := `Mathlib.Tactic.FinCases},
    {module := `Sumner_LeafAtSecondPivot}, {module := `Sumner_LeafHall}, {module := `Sumner_PureLeafTransfer},
    {module := `Mathlib.Data.Finset.Powerset}, {module := `Sumner_MoveMinimum}] {}
  let built ← importModules #[{module := `Sumner_Independent85}, {module := `Sumner_HallExample85}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.right0_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.right1_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.right1_sharp,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.right4_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.only_reversed,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.whole_reversal,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.nodes_order,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.window_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.diagonal,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.test_three,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.incoming_side,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.SmallPruned.baseZero28,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.Pruned.leftPiece_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.Pruned.before_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.Pruned.after_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.Pruned.outgoing_side,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.Pruned.independent_counts,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.completion_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.free_subset_opposite,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.gain_of_two_images,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.gain_of_releases,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.diversity_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.robust_reverse,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.gain_of_overlap_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.disjoint_entries,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.forced_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.Example.initial_blocked,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.Example.intersection,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.Example.from_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.Round85.LastLeaf.Example.original_from_cut] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-85 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
