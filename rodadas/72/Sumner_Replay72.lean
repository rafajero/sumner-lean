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

private def compilerFinsetSpec (env : Environment) (name : Name) : Bool :=
  match name with
  | .str stem last =>
    match (last.drop "_spec_".length).toNat?, specializationParts stem with
    | some k, some (op, owner) =>
      last == "_spec_" ++ toString k && (op == `List.elem || op == `Multiset.ndinsert) &&
        match env.find? owner with
        | some (.defnInfo _) => true
        | _ => false
    | _, _ => false
  | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Sumner_LeafHall}, {module := `Sumner_HallPinned}, {module := `Mathlib.Data.Fintype.Option}] {}
  let built ← importModules #[{module := `Sumner_MaximalExchange}, {module := `Sumner_DistantMoves}] {}
  let fresh := built.constants.toList.filter (fun (name, _) => (base.find? name).isNone)
  let mut declarations : HashMap Name ConstantInfo := {}
  let mut runtime : NameSet := {}
  for (name, info) in fresh do
    if let .axiomInfo _ := info then
      unless info.isUnsafe && (compilerLambda built name || compilerFinsetSpec built name) do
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.matches_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.delete_from_match,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.delete_bounds,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.retain_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.partial_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Gap.close_board,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.slide,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.no_slide_through_turn,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.tight_set,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.all_exits_blocked_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.cover_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.common_board,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.realize_exit,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.exists_maximizer,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.maximal_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.many_exits_gain,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.tournaments,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.critical_destinations,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.case_C,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.mixed_initial,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.mixed_13,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.mixed_14,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.blocked_initial,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.blocked_12,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.critical_provisional,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.named_legal,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.deep_initial,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.deep_middle,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.deep_full,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.from_eight,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.anchored_upper,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.single_walk_upper,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.only_distant_pair,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Example.all_six_gain] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-72 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
