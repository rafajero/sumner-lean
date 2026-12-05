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
  let base ← importModules #[{module := `Sumner_SevenSiteColumns}, {module := `Sumner_RouteSearch},
    {module := `Sumner_MaximalExchange}, {module := `Mathlib.Data.Nat.Bitwise}] {}
  let built ← importModules #[{module := `Sumner_MoveMinimum}] {}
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
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.ChainWitness.new_options,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.ChainWitness.residual_seven,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak.tight_before,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak.largest_subset,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak.shrink_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak.trapped_row,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak.exists_best,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.HallTiebreak.no_new_site,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.full_gives_eight,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.initial_rank,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.three_necessary,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.three_attained,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.one_vacancy_witness,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.old_pair_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.OneParentChain.outside_path,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.OneParentChain.construct,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.OneParentChain.gain_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.cover_sites,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.pool_bound,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.PairCensus.pair_obstruction,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow.neighbors_mono,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow.rank_mono,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow.blank_mem,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow.incl_write,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow.blocked_iff,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.SingleRow.threshold,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.ThreeMove.host_profile,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.ThreeMove.robust_cut,
    `SumnerLocal.ThreeArmBounds.Pivot.LeafHall.Exchange.ThreeMove.full_copy] do
    unless declarations.contains target do throw (IO.userError s!"target missing: {target}")
  IO.println s!"Kernel replay succeeded for {declarations.toList.length} declarations in the round-82 modules."
  IO.println s!"Compiler-only auxiliaries excluded: {runtime.toList.length}. No checked declaration depends on them."
