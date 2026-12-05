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
  let base ← importModules #[{module := `Sumner_ForcedCycle13}] {}
  let built ← importModules #[{module := `Sumner_FixedParents}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.transposition_labels,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.cycle_budget,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.at_most_one_of_four,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.arcs_exact,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.leaf_model,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.original_legal,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.rigid_core,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.all_destinations,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.old_mem,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.initial_rank,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.only_deficient_set,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.mobile_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.forced_layout,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.completion_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.twenty_exits,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.one_site,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.two_cycles_unavoidable,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.useful_mobile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.dispensable,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.movable_shortlist,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.orientation,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.root_connected,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.tree_acyclic,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.size_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.four_obstruction,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.tournament,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.nonregular,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.cut_of_route,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.robust_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.twin_tournament,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.twin_nonregular,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.twin_robust_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.twin_start_legal,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.same_candidates,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.same_boards,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.no_pinned_copy,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced17.one_parent_suffices] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-77 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
