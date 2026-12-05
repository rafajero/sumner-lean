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
  let base ← importModules #[{module := `Sumner_UsefulSites}, {module := `Sumner_OneSiteCycles}] {}
  let built ← importModules #[{module := `Sumner_ForcedScreen}, {module := `Sumner_ForcedProfile}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.alternates_drop_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.gain_iff_independent,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.improving_pairs,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.one_site_board,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Sites.one_site_gain,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.CycleCriterion.OneSite.two_cycle_off_chain,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.old_mem,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.arcs_exact,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.leaf_model,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.original_legal,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.initial_rank,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.all_destinations,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.rigid_core,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.no_legal_chain,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.forced_targets,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.completion_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.one_site,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.cycle_unavoidable,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.only_deficient_set,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.useful_origins,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.dispensable_exits,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.shortlist,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.movable_shortlist,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.orientation,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.root_connected,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.tree_acyclic,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.size_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.four_obstruction,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.tournament,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.nonregular,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.Forced13.robust_cut] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-76 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
