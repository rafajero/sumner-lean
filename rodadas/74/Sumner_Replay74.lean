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

private def specializationParts : Name → Option (Name × Name)
  | .str stem last =>
    if last == "_at" then some (stem, .anonymous)
    else (specializationParts stem).map (fun (orig, owner) => (orig, .str owner last))
  | _ => none

private def compilerSpec (env : Environment) (name : Name) : Bool :=
  match name with
  | .str stem last =>
    match (last.drop "_spec_".length).toNat?, specializationParts stem with
    | some k, some (op, owner) =>
      let specializedPlace := op == `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.place &&
        owner == `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.after
      last == "_spec_" ++ toString k && (op == `List.elem || op == `Multiset.ndinsert || specializedPlace) &&
        match env.find? owner with
        | some (.defnInfo _) => true
        | _ => false
    | _, _ => false
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Sumner_RouteSearch}, {module := `Sumner_DistantMoves}] {}
  let built ← importModules #[{module := `Sumner_SecondHallMove}] {}
  let fresh := built.constants.toList.filter (fun (name, _) => (base.find? name).isNone)
  let mut declarations : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh do
    if let .axiomInfo _ := info then
      unless info.isUnsafe && (compilerLambda built name || compilerSpec built name) do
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.additional_sites_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.fixed_parents_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.chain_rank_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.first_placement,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.middle_eq,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.restriction,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.fixed_parents,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.all_second_gains,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.full_copies,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.preserves_six,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.stages,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.five_leaf_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.available_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.single_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.SecondMove.two_iff] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-74 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
