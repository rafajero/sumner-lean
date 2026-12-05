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

/-- Lean 4.8 specializes the finite-search operations for these executable
definitions. Only unsafe compiler entries of the expected shape are omitted.
All references from every logical declaration are independently checked below. -/
private def compilerFinsetSpec (base env : Environment) (name : Name) : Bool :=
  match name with
  | .str stem last =>
    match (last.drop "_spec_".length).toNat?, specializationParts stem with
    | some k, some (op, owner) =>
      let operations := [`List.elem, `Multiset.ndinsert, `Finset.biUnion, `List.dedup, `List.pwFilter,
        `Multiset.toFinset, `List.filterTR.loop, `Finset.image, `Multiset.filter,
        `Array.foldrMUnsafe.fold, `Finset.filter, `Multiset.dedup, `List.foldrTR]
      let owners := [`SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.tails,
        `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.grow,
        `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.layer,
        `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.winningRoutes]
      last == "_spec_" ++ toString k && operations.contains op && owners.contains owner &&
        (base.find? op).isSome &&
        match env.find? owner with
        | some (.defnInfo _) => true
        | _ => false
    | _, _ => false
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Sumner_MaximalExchange}, {module := `Sumner_DistantMoves}, {module := `Mathlib.Data.Fin.Tuple.Basic}] {}
  let built ← importModules #[{module := `Sumner_ShortestRoutes}] {}
  let fresh := built.constants.toList.filter (fun (name, _) => (base.find? name).isNone)
  let mut declarations : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh do
    if let .axiomInfo _ := info then
      unless info.isUnsafe && (compilerLambda built name || compilerFinsetSpec base built name) do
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.mem_releaseSite,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.expose,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.neighbor_matched,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.useful_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.one_site_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.commute,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.gain_at_exit,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.layer_sub,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.layer_stable,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.mem_last_layer,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.useful_layer,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.opening,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.travel_keeps,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.construct,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.mem_tails,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.all_simple_tails,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.route_gain,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.place_eq,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.terminal_room,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.place_core,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.search_spec,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.has_maximum,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.flag_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.search_exact,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.sign_eq,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.old_board,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.deep_reaches,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.every_origin,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.pair_table,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.seven_routes,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.representative_legal,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.minimum_values,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.DeepSites.shortest] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-73 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
